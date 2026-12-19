-- Prove2me | solution 1 for Gabric2026.cor_complexity
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:37:21.674544+00:00
-- url     : https://prove2.me/submissions/64dccfca-b8e9-4254-8bdc-b3dcb1113544

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

open Gabric2026

section
variable {α : Type*} [DecidableEq α] {u w : List α}

private theorem memPal : u ∈ palFactors w ↔ u <:+: w ∧ u ≠ [] ∧ u.reverse = u := by
  simp only [palFactors, factors, Finset.mem_filter, List.mem_toFinset, List.mem_flatMap,
    List.mem_inits, List.mem_tails, List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨⟨s, ha, hb⟩, h⟩; exact ⟨⟨s, hb, ha⟩, h⟩
  · rintro ⟨⟨s, ha, hb⟩, h⟩; exact ⟨⟨s, hb, ha⟩, h⟩

private theorem palMono (h : u <:+: w) : palFactors u ⊆ palFactors w := by
  intro v hv
  obtain ⟨h₁, h₂⟩ := memPal.mp hv
  exact memPal.mpr ⟨h₁.trans h, h₂⟩

private theorem newPrefix {a : α} (h : u ∈ palFactors (a :: w) \ palFactors w) :
    u <+: a :: w ∧ u ≠ [] ∧ u.reverse = u ∧ ¬ u <:+: w := by
  obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hf, he, hp⟩ := memPal.mp hu
  have hnot : ¬ u <:+: w := fun hw => hn (memPal.mpr ⟨hw, he, hp⟩)
  exact ⟨(List.infix_cons_iff.mp hf).resolve_right hnot, he, hp, hnot⟩

private theorem newBound (a : α) (w : List α) : (palFactors (a :: w) \ palFactors w).card ≤ 1 := by
  have unique : ∀ u ∈ palFactors (a :: w) \ palFactors w,
      ∀ v ∈ palFactors (a :: w) \ palFactors w, u <+: v → u = v := by
    intro u hu v hv huv
    obtain ⟨_, _, hp, hn⟩ := newPrefix hu
    obtain ⟨hv', _, hq, _⟩ := newPrefix hv
    have hs' : u <:+ v := by simpa only [hp, hq] using List.reverse_suffix.mpr huv
    obtain ⟨t, ht⟩ := hv'
    obtain ⟨s, hs⟩ := hs'
    cases s with
    | nil => exact hs
    | cons b s =>
      rw [← hs, List.cons_append, List.cons_append] at ht
      exact (hn ⟨s, t, (List.cons.inj ht).2⟩).elim
  apply Finset.card_le_one.mpr
  intro u hu v hv
  rcases List.prefix_or_prefix_of_prefix (newPrefix hu).1 (newPrefix hv).1 with h | h
  · exact unique u hu v hv h
  · exact (unique v hv u hu h).symm

private theorem palBound (w : List α) : (palFactors w).card ≤ w.length := by
  induction w with
  | nil => simp [palFactors, factors]
  | cons a w ih =>
    have sub := palMono (List.suffix_cons a w).isInfix
    have diff := newBound a w
    rw [List.length_cons, ← Finset.card_sdiff_add_card_eq_card sub]
    omega

end

private theorem richStep {α : Type*} [DecidableEq α] {a : α} {w : List α} (h : IsRich (a :: w)) :
    IsRich w ∧ ∃ p ∈ palFactors (a :: w) \ palFactors w, p.head? = some a := by
  have hb := palBound w
  have hs := palMono (List.suffix_cons a w).isInfix
  have hc := Finset.card_sdiff_add_card_eq_card hs
  unfold IsRich at *
  rw [List.length_cons] at h
  have hu := newBound a w
  refine ⟨by omega, ?_⟩
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (palFactors (a :: w) \ palFactors w).card by omega)
  obtain ⟨pref, hn, _⟩ := newPrefix hp
  obtain ⟨t,rfl,_⟩ := (List.prefix_cons_iff.mp pref).resolve_left hn
  exact ⟨_, hp, rfl⟩

section
variable {α : Type*} {u r : List α}

private theorem least_spec (hu : u ≠ []) :
    0 < per u ∧ per u ≤ u.length ∧ List.HasPeriod u (per u) := by
  have h : per u ∈ {p | p ≤ u.length ∧ (HasPeriod u p ∨ p = u.length)} :=
    Nat.sInf_mem ⟨u.length, le_rfl, Or.inr rfl⟩
  obtain ⟨hle, hp | hp⟩ := h
  · exact ⟨hp.1, hle, List.hasPeriod_iff_getElem?.2 fun i hi => hp.2 i (by omega)⟩
  · rw [hp]
    exact ⟨List.length_pos_iff.mpr hu, le_rfl, List.hasPeriod_of_length_le _ _ le_rfl⟩

private theorem least_le {p : ℕ} (hp : 0 < p) (h : List.HasPeriod u p) : per u ≤ p := by
  unfold per
  by_cases hle : p ≤ u.length
  · exact Nat.sInf_le ⟨hle, Or.inl ⟨hp, fun i hi => List.hasPeriod_iff_getElem?.1 h i (by omega)⟩⟩
  · exact le_trans (Nat.sInf_le (m := u.length) ⟨le_rfl, Or.inr rfl⟩) (by omega)

private theorem drop_pal (h : u.reverse = u) (i : ℕ) :
    (u.drop i).reverse = u.drop i ↔ List.HasPeriod u i := by
  rw [List.reverse_drop, h, eq_comm, ← List.length_drop (i := i) (l := u),
    ← List.prefix_iff_eq_take, ← List.prefix_append_right_inj (u.take i), List.take_append_drop]
  rfl

variable [DecidableEq α]

private theorem parent_eq (hu : u ≠ []) (h : u.reverse = u) : lpps u = u.drop (per u) := by
  obtain ⟨hp, hle, hper⟩ := least_spec hu
  let P : ℕ → Bool := fun i => decide ((u.tail.drop i).reverse = u.tail.drop i)
  have no : (List.range (per u - 1)).find? P = none := by
    apply List.find?_eq_none.mpr
    intro i hi hh
    have hi' := List.mem_range.mp hi
    simp only [P, List.drop_tail, decide_eq_true_eq] at hh
    have := least_le (by omega : 0 < i + 1) ((drop_pal h _).mp hh)
    omega
  have yes : P (per u - 1) := by
    simpa only [P, List.drop_tail, Nat.sub_add_cancel hp, decide_eq_true_eq] using
      (drop_pal h _).mpr hper
  have found : (List.range (u.tail.length + 1)).find? P = some (per u - 1) := by
    rw [show u.tail.length + 1 = (per u - 1 + 1) + (u.length - per u) by
      rw [List.length_tail]; omega, List.range_add, List.range_succ, List.find?_append,
      List.find?_append, no, List.find?_cons_of_pos yes]
    rfl
  unfold lpps lps
  rw [List.find?_map]
  change ((List.find? P _).map (fun i => u.tail.drop i)).getD [] = _
  rw [found]
  simp only [Option.map_some, Option.getD_some, List.drop_tail, Nat.sub_add_cancel hp]

private theorem edge (hu : u ≠ []) (h : u.reverse = u) (e : lpps u = r) :
    per u = u.length - r.length ∧ per r ≤ per u ∧ List.HasPeriod r (per u) ∧
    u = u.take (per u) ++ r ∧ r <+: u := by
  obtain ⟨hp, hle, hper⟩ := least_spec hu
  rw [parent_eq hu h] at e
  subst r
  have hr := hper.infix (List.drop_suffix (per u) u).isInfix
  exact ⟨by rw [List.length_drop]; omega, least_le hp hr, hr,
    (List.take_append_drop _ _).symm, hper.drop_prefix _⟩


private theorem longestPrefix {p : List α} (hu : u ≠ []) (h : u.reverse = u) (e : lpps u = r)
    (hp : p.reverse = p) (hi : p <+: u) (hl : p.length < u.length) : p.length ≤ r.length := by
  have hs : p <:+ u := by simpa only [h,hp] using List.reverse_suffix.mpr hi
  obtain ⟨s,hs⟩ := hs
  have len : s.length + p.length = u.length := by rw [← hs, List.length_append]
  have hh : u.drop s.length = p := by rw [← hs, List.drop_left]
  have period := (drop_pal h s.length).mp (by rw [hh, hp])
  have hle := least_le (by omega : 0 < s.length) period
  have := (edge hu h e).1
  omega

end

section
variable {q : ℕ} {w p u v r : List (Fin q)} {a b c : Fin q}

private theorem memFactor : u ∈ factors w ↔ u <:+: w := by
  simp only [factors, List.mem_toFinset, List.mem_flatMap, List.mem_inits, List.mem_tails,
    List.infix_iff_prefix_suffix]
  exact exists_congr fun _ => and_comm

private def sides (w r : List (Fin q)) (a b : Fin q) :=
  (a :: (r ++ [b])) <:+: w ∨ (b :: (r ++ [a])) <:+: w

private theorem sw {t : Fin q × Fin q} :
    t ∈ switches w u ↔ t.1 < t.2 ∧ sides w u t.1 t.2 := by
  simp only [switches, Finset.mem_filter, Finset.mem_univ, true_and, List.cons_append,
    memFactor, sides]

private theorem swMono (hw : u <:+: w) (r : List (Fin q)) : switches u r ⊆ switches w r := by
  intro t ht
  obtain ⟨lt, h⟩ := sw.mp ht
  exact sw.mpr ⟨lt,h.imp (fun x => x.trans hw) (fun x => x.trans hw)⟩

private theorem freshPrefix (hu : u <+: a :: w) (hp : u.reverse = u)
    (hv : v <+: u) (hl : v.length < u.length) : v.reverse <:+: w := by
  have hs : v.reverse <:+ u := by simpa only [hp] using List.reverse_suffix.mpr hv
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := hu
  cases s with
  | nil => simp at hs; rw [← hs, List.length_reverse] at hl; omega
  | cons b s =>
    rw [← hs, List.cons_append, List.cons_append] at ht
    exact ⟨s,t,(List.cons.inj ht).2⟩

private theorem shorter (hp : p ∈ palFactors (a :: w) \ palFactors w)
    (hu : u.reverse = u) (hne : a ≠ b) (pref : a :: (u ++ [b]) <+: a :: w)
    (hn : ¬ sides w u a b) : p <+: a :: u := by
  obtain ⟨hp',_,hpal,_⟩ := newPrefix hp
  suffices p.length < (a :: (u ++ [b])).length from List.prefix_of_prefix_length_le hp'
    ((List.cons_prefix_cons.mpr ⟨rfl,List.prefix_append _ _⟩).trans pref) (by simp at *; omega)
  by_contra! h
  have sub := List.prefix_of_prefix_length_le pref hp' h
  rcases h.eq_or_lt with eq | lt
  · have he := sub.eq_of_length eq
    rw [← he, List.reverse_cons, List.reverse_append, hu, List.reverse_singleton,
      List.singleton_append, List.cons_append] at hpal
    exact hne (List.cons.inj hpal).1.symm
  · have hi := freshPrefix hp' hpal sub lt
    exact hn (.inr (by simpa [hu] using hi))

private theorem border (hu : u ≠ []) (h : u.reverse = u) (e : lpps u = r) :
    ∃ c t, u = r ++ c :: t := by
  obtain ⟨he,_,_,_,pref⟩ := edge hu h e
  have := (least_spec hu).1
  obtain ⟨t,ht⟩ := pref
  cases t with
  | nil => simp at ht; subst u; omega
  | cons c t => exact ⟨c,t,ht.symm⟩

private theorem innerBound (hp : p.reverse = p) (hpre : p <+: a :: u)
    (hu : u ≠ []) (h : u.reverse = u) (e : lpps u = r) : p.length ≤ r.length + 2 := by
  rcases List.prefix_cons_iff.mp hpre with rfl | ⟨t,rfl,ht⟩
  · simp
  cases he : t.reverse with
  | nil => simp at he; subst t; simp
  | cons b s =>
    rw [List.reverse_cons, he, List.cons_append] at hp
    obtain ⟨rfl, hst⟩ := List.cons.inj hp
    have hs : s.reverse = s := by
      rw [← hst, List.reverse_append, List.reverse_singleton, List.singleton_append] at he
      exact (List.cons.inj he).2
    have ls := ht.length_le
    rw [← hst] at ht ls ⊢
    have le := longestPrefix hu h e hs ((List.prefix_append _ _).trans ht)
      (by simp at ls; omega)
    simp; omega

private theorem noOld (hp : p ∈ palFactors (a :: w) \ palFactors w) (hr : r.reverse = r)
    (pref : p <+: a :: (r ++ [c])) : ¬ sides w r a c := by
  obtain ⟨_,_,hp',hn⟩ := newPrefix hp
  rintro (h | h)
  · exact hn (pref.isInfix.trans h)
  · have hs := List.reverse_suffix.mpr pref
    simp only [List.reverse_cons, List.reverse_append, hr, hp'] at hs
    exact hn (hs.isInfix.trans h)

private def ordered (a b : Fin q) := if a < b then (a,b) else (b,a)

private theorem introduced {t : Fin q × Fin q}
    (ht : t ∈ switches (a :: w) u) (hn : t ∉ switches w u) :
    ∃ b, a ≠ b ∧ t = ordered a b ∧ (a :: (u ++ [b])) <+: a :: w ∧ ¬ sides w u a b := by
  obtain ⟨lt, h | h⟩ := sw.mp ht
  · rcases List.infix_cons_iff.mp h with hp | hi
    · obtain ⟨he,_⟩ := List.cons_prefix_cons.mp hp
      subst a
      exact ⟨_,lt.ne, by simp [ordered, lt], hp, fun h => hn (sw.mpr ⟨lt,h⟩)⟩
    · exact (hn (sw.mpr ⟨lt,.inl hi⟩)).elim
  · rcases List.infix_cons_iff.mp h with hp | hi
    · obtain ⟨he,_⟩ := List.cons_prefix_cons.mp hp
      subst a
      exact ⟨_,lt.ne', by simp [ordered, not_lt.mpr lt.le], hp,
        fun h => hn (sw.mpr ⟨lt,Or.symm h⟩)⟩
    · exact (hn (sw.mpr ⟨lt,.inr hi⟩)).elim

private def tickets (F : Finset (List (Fin q))) (w : List (Fin q)) :=
  F.sigma (fun u => switches w u)

private theorem budget (w : List (Fin q)) (hw : IsRich w) (F : Finset (List (Fin q)))
    (anti : ∀ u ∈ F, ∀ v ∈ F, u <+: v → u = v)
    (B : List (Fin q) → Finset (Fin q)) (mono : ∀ w a, B w ⊆ B (a :: w))
    (charge : ∀ w a p, p ∈ palFactors (a :: w) \ palFactors w →
      ∀ u ∈ F, ∀ b, a ≠ b → (a :: (u ++ [b])) <+: (a :: w) → ¬ sides w u a b →
      a ∈ B (a :: w) ∧ a ∉ B w ∧ (B w).Nonempty) :
    ∑ u ∈ F, (switches w u).card ≤ (B w).card - 1 := by
  rw [← Finset.card_sigma]
  change (tickets F w).card ≤ _
  induction w with
  | nil =>
    have hempty : tickets F [] = ∅ := by
      ext ⟨u,t⟩
      simp only [tickets, Finset.mem_sigma, sw, sides, Finset.notMem_empty, iff_false]
      rintro ⟨_,_,h | h⟩ <;> have := h.length_le <;> simp at this
    simp [hempty]
  | cons a w ih =>
    obtain ⟨hr,p,hp,_⟩ := richStep hw
    specialize ih hr
    have sub : tickets F w ⊆ tickets F (a :: w) := by
      intro k hk
      obtain ⟨hu, ht⟩ := Finset.mem_sigma.mp hk
      exact Finset.mem_sigma.mpr ⟨hu, swMono (List.suffix_cons a w).isInfix _ ht⟩
    have spec (k) (hk : k ∈ tickets F (a :: w) \ tickets F w) :
        k.1 ∈ F ∧ ∃ b, a ≠ b ∧ k.2 = ordered a b ∧ (a :: (k.1 ++ [b])) <+: a :: w ∧
          ¬ sides w k.1 a b := by
      obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hk
      obtain ⟨hu,ht⟩ := Finset.mem_sigma.mp hm
      exact ⟨hu, introduced ht (fun h => hn (Finset.mem_sigma.mpr ⟨hu,h⟩))⟩
    have single : (tickets F (a :: w) \ tickets F w).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      rintro ⟨u,t⟩ ht ⟨v,z⟩ hz
      obtain ⟨hu,b,_,et,hb,_⟩ := spec _ ht
      obtain ⟨hv,c,_,ez,hc,_⟩ := spec _ hz
      change t = _ at et
      change z = _ at ez
      have pu : u ++ [b] <+: w := (List.cons_prefix_cons.mp hb).2
      have pv : v ++ [c] <+: w := (List.cons_prefix_cons.mp hc).2
      have eq : u = v := by
        rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans pu)
          ((List.prefix_append _ _).trans pv) with h | h
        · exact anti u hu v hv h
        · exact (anti v hv u hu h).symm
      subst v
      have eq' := (List.prefix_of_prefix_length_le pu pv (by simp)).eq_of_length (by simp)
      have bc : b = c := by simpa using eq'
      rw [et, ez, bc]
    rw [← Finset.card_sdiff_add_card_eq_card sub]
    by_cases h : (tickets F (a :: w) \ tickets F w).Nonempty
    · obtain ⟨k,hk⟩ := h
      obtain ⟨hu,b,hne,_,pref,hn⟩ := spec k hk
      obtain ⟨ha,hnot,hold⟩ := charge w a p hp _ hu b hne pref hn
      have lt := Finset.card_lt_card (show B w ⊂ B (a :: w) from
        ⟨mono w a, fun h => hnot (h ha)⟩)
      have := Finset.card_pos.mpr hold
      omega
    · have := Finset.card_le_card (mono w a)
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      omega

private theorem rootCount (hw : IsRich w) : (switches w []).card ≤ q - 1 := by
  have bound := budget w hw {[]} (by simp) List.toFinset (by simp) (by
    intro w a p hp u hu b hne pref hn
    simp only [Finset.mem_singleton] at hu
    subst u
    have sub := shorter hp rfl hne pref hn
    have he : p = [a] := sub.eq_of_length_le (List.length_pos_iff.mpr (newPrefix hp).2.1)
    obtain ⟨_,_,_,hf⟩ := newPrefix hp
    rw [he, List.singleton_infix_iff] at hf
    have hb : b ∈ w := (List.cons_prefix_cons.mp pref).2.subset (by simp)
    exact ⟨by simp, by simpa using hf, ⟨b, by simpa using hb⟩⟩)
  have hq : w.toFinset.card ≤ q := by simpa using Finset.card_le_univ w.toFinset
  simpa using bound.trans (Nat.sub_le_sub_right hq 1)

private def pool (w r : List (Fin q)) (c : Fin q) :=
  Finset.univ.filter (fun a => a :: (r ++ [c]) <:+: w ∨ c :: (r ++ [a]) <:+: w)

private theorem memPool : a ∈ pool w r c ↔ sides w r a c := by simp [pool, sides]

private def incident (w r : List (Fin q)) (c : Fin q) :=
  (switches w r).filter fun t => t.1 = c ∨ t.2 = c

private theorem poolBound (w r : List (Fin q)) (c : Fin q) :
    (pool w r c).card - 1 ≤ (incident w r c).card := by
  apply Finset.pred_card_le_card_erase (a := c) |>.trans
  apply Finset.card_le_card_of_injOn (fun a => ordered a c)
  · intro a ha
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
    have h := memPool.mp ha
    simp only [ordered, Finset.mem_coe]
    split
    · rename_i lt
      exact Finset.mem_filter.mpr ⟨sw.mpr ⟨lt,h⟩, .inr rfl⟩
    · rename_i nlt
      exact Finset.mem_filter.mpr ⟨sw.mpr ⟨by simp; omega, Or.symm h⟩, .inl rfl⟩
  · intro a _ b _ he
    simp only [ordered] at he
    split at he <;> split at he <;> simp at he <;> grind

private theorem incidentSum (w r : List (Fin q)) :
    ∑ c, (incident w r c).card = 2 * (switches w r).card := by
  have eq (c : Fin q) : (incident w r c).card =
      ∑ t ∈ switches w r, ((if t.1 = c then 1 else 0) + (if t.2 = c then 1 else 0) : ℕ) := by
    unfold incident
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    have := (sw.mp ht).1.ne
    split_ifs <;> grind
  simp_rw [eq]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, mul_comm]

private theorem classBound (hw : IsRich w) (hr : r.reverse = r) (F : Finset (List (Fin q)))
    (c : Fin q) (H : ∀ u ∈ F, u ≠ [] ∧ u.reverse = u ∧ lpps u = r ∧ ∃ t, u = r ++ c :: t) :
    ∑ u ∈ F, (switches w u).card ≤ (incident w r c).card := by
  refine le_trans ?_ (poolBound w r c)
  apply budget w hw F _ (fun v => pool v r c)
  · intro v a b hb
    exact memPool.mpr ((memPool.mp hb).imp List.infix_cons List.infix_cons)
  · intro v a p hp u hu b hne pref hn
    obtain ⟨hu',h,e,t,ht⟩ := H u hu
    have up : r ++ [c] <+: u := ⟨t, by simp [ht]⟩
    have us : c :: r <:+ u := by simpa [h,hr] using List.reverse_suffix.mpr up
    have hpre : a :: (r ++ [c]) <+: a :: v := List.cons_prefix_cons.mpr
      ⟨rfl, (up.trans (List.prefix_append _ _)).trans (List.cons_prefix_cons.mp pref).2⟩
    have hshort := shorter hp h hne pref hn
    have hl := innerBound (newPrefix hp).2.2.1 hshort hu' h e
    refine ⟨memPool.mpr (.inl hpre.isInfix), memPool.not.mpr (noOld hp hr ?_),
      ⟨b,memPool.mpr (.inr ?_)⟩⟩
    · exact List.prefix_of_prefix_length_le (newPrefix hp).1 hpre (by simp; omega)
    · obtain ⟨s,hs⟩ := us
      have hi : c :: (r ++ [b]) <:+ u ++ [b] := ⟨s, by rw [← hs]; simp⟩
      exact hi.isInfix.trans (List.cons_prefix_cons.mp pref).2.isInfix
  · intro u hu v hv huv
    obtain ⟨hu',h,e,_⟩ := H u hu
    obtain ⟨hv',h',e',_⟩ := H v hv
    apply huv.eq_of_length_le
    by_contra! lt
    have le := longestPrefix hv' h' e' h huv lt
    have he := (edge hu' h e).1
    have := (least_spec hu').1
    omega

end

private theorem branching (q : ℕ) (w : List (Fin q)) (hw : IsRich w) :
    (switches w []).card ≤ q - 1 ∧
    ∀ r ∈ insert [] (palFactors w),
      (∀ u ∈ palFactors w, lpps u = r → (switches w u).card ≤ (switches w r).card) ∧
      ∑ u ∈ (palFactors w).filter (fun u => lpps u = r), (switches w u).card
        ≤ 2 * (switches w r).card := by
  refine ⟨rootCount hw, ?_⟩
  intro r hr
  have pal : r.reverse = r := by
    rcases Finset.mem_insert.mp hr with rfl | h
    · rfl
    · exact (memPal.mp h).2.2
  constructor
  · intro u hu e
    obtain ⟨_,hn,hp⟩ := memPal.mp hu
    obtain ⟨c,hc⟩ := border hn hp e
    have he := classBound hw pal {u} c (by simpa using And.intro hn ⟨hp,e,hc⟩)
    simpa using he.trans (Finset.card_filter_le _ _)
  · let F := (palFactors w).filter (fun u => lpps u = r)
    have assign (u) (hu : u ∈ F) : ∃ c t, u = r ++ c :: t := by
      obtain ⟨hm,e⟩ := Finset.mem_filter.mp hu
      obtain ⟨_,hn,hp⟩ := memPal.mp hm
      exact border hn hp e
    by_cases hq : Nonempty (Fin q)
    · choose! color hc using assign
      rw [← Finset.sum_fiberwise F color, ← incidentSum]
      apply Finset.sum_le_sum
      intro c _
      apply classBound hw pal
      intro u hu
      obtain ⟨h,he⟩ := Finset.mem_filter.mp hu
      obtain ⟨hm,e⟩ := Finset.mem_filter.mp h
      obtain ⟨_,hn,hp⟩ := memPal.mp hm
      exact ⟨hn,hp,e,he ▸ hc u h⟩
    · have he : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => hq ⟨(assign u hu).choose⟩
      change (∑ u ∈ F, (switches w u).card) ≤ _
      rw [he, Finset.sum_empty]
      exact Nat.zero_le _

section
variable {α : Type*} {u r : List α} [DecidableEq α]
private theorem short_edge (hu : u ≠ []) (h : u.reverse = u) (hr : r ≠ [])
    (e : lpps u = r) (lt : per u < max (per r) (r.length + 1 - per r)) :
    u = r.take (per r) ++ r := by
  obtain ⟨_, hle, hper, hu', pref⟩ := edge hu h e
  obtain ⟨hp, _, hrper⟩ := least_spec hr
  have huPos := (least_spec hu).1
  have g := hrper.gcd hper (by omega)
  have he := le_antisymm (Nat.gcd_le_left (per u) hp)
    (least_le (Nat.gcd_pos_of_pos_left _ hp) g)
  have dvd := Nat.gcd_eq_left_iff_dvd.mp he
  have heq : u = r.take (per u) ++ r := by
    obtain ⟨t, ht⟩ := pref
    have htake : u.take (per u) = r.take (per u) := by
      exact (congrArg (List.take (per u)) ht.symm).trans (List.take_append_of_le_length (by omega))
    rw [htake] at hu'
    exact hu'
  have hsmall : List.HasPeriod u (per r) := by
    rw [heq]
    exact hrper.take_append _ _ _ dvd (by omega)
  rwa [le_antisymm hle (least_le hp hsmall)]

private theorem edgePeriods {α : Type*} [DecidableEq α] (w r : List α) (hr : r ∈ palFactors w) :
    (∀ u ∈ palFactors w, lpps u = r → per u = u.length - r.length ∧ per r ≤ per u) ∧
    ((palFactors w).filter (fun u => lpps u = r ∧
        per u < max (per r) (r.length + 1 - per r))).card ≤ 1 := by
  constructor
  · intro u hu e
    obtain ⟨_, hn, hp⟩ := Finset.mem_filter.mp hu
    have a := edge hn hp e
    exact ⟨a.1, a.2.1⟩
  · apply Finset.card_le_one.mpr
    intro u hu v hv
    simp only [palFactors, Finset.mem_filter] at hu hv hr
    exact (short_edge hu.1.2.1 hu.1.2.2 hr.2.1 hu.2.1 hu.2.2).trans
      (short_edge hv.1.2.1 hv.1.2.2 hr.2.1 hv.2.1 hv.2.2).symm

end

private def score (p m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, a, b => if min a b ≤ p ∧ a + b ≤ m+1 then
      1 + score p m f a (a+b) + score p m f (a+b) b else 0

section
variable {p m f g a b c d : ℕ}

private theorem reflScore (p m f a b : ℕ) : score p m f a b = score p m f b a := by
  induction f generalizing a b with
  | zero => rfl
  | succ f ih =>
    rw [score, score, min_comm b a, Nat.add_comm b a, ih a (a+b), ih (a+b) b]
    split <;> omega

private theorem fewer (hf : f ≤ g) (ha : a ≤ c) (hb : b ≤ d) :
    score p m f c d ≤ score p m g a b := by
  induction f generalizing g a b c d with
  | zero => exact Nat.zero_le _
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [score, score]
      split
      · rename_i h
        rw [if_pos (by omega)]
        exact Nat.add_le_add (Nat.add_le_add_left (ih (by omega) ha (Nat.add_le_add ha hb)) _)
          (ih (by omega) (Nat.add_le_add ha hb) hb)
      · exact Nat.zero_le _

private def box (p m : ℕ) := (Finset.Icc 1 p ×ˢ Finset.Icc 1 (m+1)) ∪
    (Finset.Icc 1 (m+1) ×ˢ Finset.Icc 1 p)

private theorem boxMem : (a,b) ∈ box p m ↔
    (1 ≤ a ∧ a ≤ p) ∧ (1 ≤ b ∧ b ≤ m+1) ∨ (1 ≤ a ∧ a ≤ m+1) ∧ (1 ≤ b ∧ b ≤ p) := by
  simp [box]

private theorem rootScore (p m f : ℕ) (hp : 1 ≤ p) : score p m f 1 1 ≤ 2*p*(m+1) := by
  cases f with
  | zero => exact Nat.zero_le _
  | succ f =>
    let S : ℕ × ℕ → ℕ := fun t => score p m (f+1) t.1 t.2
    let D := box p m
    have root : (1,1) ∈ D := boxMem.mpr (by omega)
    have card : D.card ≤ 2*p*(m+1) := by
      apply le_trans (Finset.card_union_le _ _)
      simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
      nlinarith
    have step (t : ℕ × ℕ) : S t ≤ 1 + S (child false t) + S (child true t) := by
      rcases t with ⟨a,b⟩
      change score p m (f+1) a b ≤ _
      rw [score]
      split
      · exact Nat.add_le_add (Nat.add_le_add_left (fewer (Nat.le_succ f) le_rfl le_rfl) _)
          (fewer (Nat.le_succ f) le_rfl le_rfl)
      · exact Nat.zero_le _
    have all := Finset.sum_le_sum (s := D) (fun t _ => step t)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at all
    have inj (z : Bool) : Set.InjOn (child z) D := by
      rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
      cases z <;> simp [child] at he ⊢ <;> omega
    have sep : Disjoint (D.image (child false)) (D.image (child true)) := by
      apply Finset.disjoint_left.mpr
      intro t hx hy
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨c,d⟩,hcd,he⟩ := Finset.mem_image.mp hy
      have := boxMem.mp hab
      have := boxMem.mp hcd
      simp [child] at he; omega
    let C := D.image (child false) ∪ D.image (child true)
    have hsum : (∑ t ∈ C, S t) = (∑ t ∈ D, S (child false t)) + ∑ t ∈ D, S (child true t) := by
      rw [Finset.sum_union sep, Finset.sum_image (inj false), Finset.sum_image (inj true)]
    have noRoot : (1,1) ∉ C := by
      intro h
      rcases Finset.mem_union.mp h with h | h <;>
        obtain ⟨⟨a,b⟩,hab,eq⟩ := Finset.mem_image.mp h <;>
        have := boxMem.mp hab <;> simp [child] at eq <;> omega
    have pos (a b : ℕ) (h : (a,b) ∈ C) : 0 < a ∧ 0 < b := by
      rcases Finset.mem_union.mp h with h | h <;>
        obtain ⟨⟨x,y⟩,hxy,eq⟩ := Finset.mem_image.mp h <;>
        have := boxMem.mp hxy <;> simp [child] at eq <;> omega
    have vanish : ∑ t ∈ C, S t = ∑ t ∈ C ∩ D, S t := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      rintro ⟨a,b⟩ h hn
      have := pos a b h
      have hout : (a,b) ∉ D := fun hd => hn (Finset.mem_inter.mpr ⟨h,hd⟩)
      have out := mt boxMem.mpr hout
      change score p m (f+1) a b = 0
      rw [score, if_neg (by omega)]
    have bound : ∑ t ∈ C ∩ D, S t ≤ ∑ t ∈ D.erase (1,1), S t := by
      apply Finset.sum_le_sum_of_subset
      intro t ht
      obtain ⟨hc,hd⟩ := Finset.mem_inter.mp ht
      exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,hd⟩
    rw [Finset.sum_erase_add _ _ root |>.symm] at all
    change S (1,1) ≤ _
    omega

end

section
variable {q : ℕ} {w : List (Fin q)}

private noncomputable def credit (p m : ℕ) (r : List (Fin q)) :=
  score p m (m+1-r.length) (per r) (r.length+1-per r)

private theorem spend (hw : IsRich w) (p m : ℕ) (r : List (Fin q)) (hr : r ∈ palFactors w)
    (hl : r.length ≤ m) (hp : per r ≤ p) (F : Finset (List (Fin q))) (hs : F ⊆ palFactors w) :
    (switches w r).card + ∑ u ∈ F.filter (fun u => lpps u = r), (switches w u).card * credit p m u ≤
      (switches w r).card * credit p m r := by
  classical
  let E := fun u => (switches w u).card
  let s := F.filter (fun u => lpps u = r)
  let a := per r
  let b := r.length + 1 - per r
  let f := m - r.length
  let lo := score p m f (min a b) (r.length + 1)
  let hi := score p m f (max a b) (r.length + 1)
  let short := fun u : List (Fin q) => per u < max a b
  have hle : hi ≤ lo := fewer le_rfl (min_le_max) le_rfl
  obtain ⟨hp',_,_⟩ := least_spec (memPal.mp hr).2.1
  have plen := (least_spec (memPal.mp hr).2.1).2.1
  have ab : a+b = r.length+1 := by unfold a b; omega
  have value : credit p m r = 1 + lo + hi := by
    change score p m (m+1-r.length) a b = _
    rw [show m+1-r.length = f+1 by unfold f; omega, score,
      if_pos ⟨(min_le_left _ _).trans hp,by omega⟩, ab, reflScore p m f (r.length+1) b]
    unfold lo hi
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; omega
  obtain ⟨_,branch⟩ := branching q w hw
  obtain ⟨each,total⟩ := branch r (Finset.mem_insert_of_mem hr)
  have mass : ∑ u ∈ s, E u ≤ 2 * E r :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hs)) total
  have small : (s.filter short).card ≤ 1 := by
    apply le_trans (Finset.card_le_card _) (edgePeriods w r hr).2
    intro u hu
    obtain ⟨hu,ht⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hs hu,he,ht⟩
  have msmall : ∑ u ∈ s.filter short, E u ≤ E r := by
    have h := Finset.sum_le_sum (s := s.filter short) (g := fun _ => E r) (f := E) (by
      intro u hu
      obtain ⟨hu,_⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
      exact each u (hs hu) he)
    rw [Finset.sum_const, smul_eq_mul] at h
    exact h.trans (by simpa using Nat.mul_le_mul_right (E r) small)
  have childBound (u) (hu : u ∈ s) : E u * credit p m u ≤
      E u * hi + (if short u then E u * (lo-hi) else 0) := by
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨eq,hle',_,_,_⟩ := edge (memPal.mp (hs hu)).2.1 (memPal.mp (hs hu)).2.2 he
    have pos := (least_spec (memPal.mp (hs hu)).2.1).1
    have hlen : u.length+1-per u = r.length+1 := by omega
    have fuel : m+1-u.length ≤ f := by unfold f; omega
    unfold credit
    rw [hlen]
    split
    · rw [← Nat.mul_add, Nat.add_sub_of_le hle]
      exact Nat.mul_le_mul_left _ (fewer fuel ((min_le_left a b).trans hle') le_rfl)
    · rename_i h
      rw [Nat.add_zero]
      exact Nat.mul_le_mul_left _ (fewer fuel (le_of_not_gt h) le_rfl)
  have all := Finset.sum_le_sum childBound
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul] at all
  have paid := all.trans (Nat.add_le_add (Nat.mul_le_mul_right hi mass)
    (Nat.mul_le_mul_right (lo-hi) msmall))
  rw [value]
  change E r + (∑ u ∈ s, E u * credit p m u) ≤ E r * (1+lo+hi)
  nlinarith [congrArg (fun n => E r * n) (Nat.add_sub_of_le hle)]

end

private theorem flanks (q : ℕ) (w : List (Fin q)) (hw : IsRich w) (p m : ℕ) (hp : 1 ≤ p)
    (_hpm : p ≤ m) : flankCount w p m ≤ 4 * (q - 1) * p * (m + 1) := by
  classical
  let F := (palFactors w).filter (fun r => r.length ≤ m ∧ per r ≤ p)
  let cost := fun r => (switches w r).card * credit p m r
  let sub := fun r => ∑ u ∈ F.filter (fun u => lpps u = r), cost u
  have hs : F ⊆ palFactors w := Finset.filter_subset _ _
  have parent (u) (hu : u ∈ F) : lpps u ∈ insert [] F := by
    obtain ⟨h,hl,hp'⟩ := Finset.mem_filter.mp hu
    obtain ⟨hi,hn,hpal⟩ := memPal.mp h
    obtain ⟨eq,hle,_,_,pre⟩ := edge hn hpal (r := lpps u) rfl
    by_cases he : lpps u = []
    · exact Finset.mem_insert.mpr (.inl he)
    have hrev : (lpps u).reverse = lpps u := by
      rw [parent_eq hn hpal]
      exact (drop_pal hpal _).mpr (least_spec hn).2.2
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨memPal.mpr ⟨pre.isInfix.trans hi,he,hrev⟩, pre.length_le.trans hl,hle.trans hp'⟩)
  have partition : ∑ r ∈ insert [] F, sub r = ∑ u ∈ F, cost u :=
    Finset.sum_fiberwise_of_maps_to parent cost
  have nil : [] ∉ F := fun h => (memPal.mp (hs h)).2.1 rfl
  rw [Finset.sum_insert nil] at partition
  have all := Finset.sum_le_sum (s := F) (f := fun r => (switches w r).card + sub r) (g := cost) (by
    intro r hr
    obtain ⟨hr,hl,hpr⟩ := Finset.mem_filter.mp hr
    exact spend hw p m r hr hl hpr F hs)
  rw [Finset.sum_add_distrib] at all
  have total : flankCount w p m ≤ sub [] := by
    change (∑ r ∈ F, (switches w r).card) ≤ _
    omega
  have first := (branching q w hw).2 [] (Finset.mem_insert_self _ _)
  let roots := F.filter (fun u => lpps u = [])
  have mass : ∑ u ∈ roots, (switches w u).card ≤ 2*(q-1) :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hs))
      (first.2.trans (Nat.mul_le_mul_left 2 (rootCount hw)))
  have bound (u) (hu : u ∈ roots) : cost u ≤ (switches w u).card * (2*p*(m+1)) := by
    obtain ⟨pos,hle,_⟩ := least_spec (memPal.mp (hs (Finset.mem_filter.mp hu).1)).2.1
    apply Nat.mul_le_mul_left
    exact le_trans (fewer le_rfl pos (by omega)) (rootScore p m _ hp)
  have c := Finset.sum_le_sum bound
  rw [← Finset.sum_mul] at c
  exact total.trans (c.trans ((Nat.mul_le_mul_right _ mass).trans (by nlinarith)))

section
variable {k : ℕ} {w r : List (Fin k)} {a b : Fin k}

private def extLetters (w r : List (Fin k)) :=
  Finset.univ.filter fun a => a :: r <:+: w ∨ r ++ [a] <:+: w

private theorem memExt : a ∈ extLetters w r ↔ a :: r <:+: w ∨ r ++ [a] <:+: w := by
  simp [extLetters]

private theorem repeated (hw : IsRich (b :: w)) (hr : r.reverse = r) (hi : r <:+: w)
    (hp : r ++ [a] <+: b :: w) : a :: r <:+: b :: w := by
  obtain ⟨_,p,hp',_⟩ := richStep hw
  obtain ⟨pref,_,pal,hn⟩ := newPrefix hp'
  have hl : r.length < p.length := by
    by_contra! le
    exact hn ((List.prefix_of_prefix_length_le pref ((List.prefix_append _ _).trans hp) le).isInfix.trans hi)
  have sub := List.prefix_of_prefix_length_le hp pref (by simp; omega)
  have hs : a :: r <:+ p := by simpa [pal,hr] using List.reverse_suffix.mpr sub
  exact hs.isInfix.trans pref.isInfix

private theorem extBound (hw : IsRich w) (hr : r.reverse = r) :
    (extLetters w r).card ≤ (switches w r).card + 1 := by
  induction w with
  | nil =>
    have hnil : extLetters [] r = ∅ := by
      ext b
      simp only [memExt,Finset.notMem_empty,iff_false]
      rintro (h | h) <;> have := h.length_le <;> simp at this
    simp [hnil]
  | cons a w ih =>
    specialize ih (richStep hw).1
    by_cases tiny : (extLetters (a :: w) r).card ≤ 1
    · omega
    have pair : 1 < (extLetters (a :: w) r).card := by omega
    have hi : r <:+: w := by
      by_contra hn
      have right (b) (hb : b ∈ extLetters (a :: w) r) : r ++ [b] <+: a :: w := by
        rcases memExt.mp hb with h | h
        · rcases List.infix_cons_iff.mp h with p | p
          · exact (hn (List.cons_prefix_cons.mp p).2.isInfix).elim
          · exact (hn ((List.suffix_cons _ _).isInfix.trans p)).elim
        · exact (List.infix_cons_iff.mp h).resolve_right fun p => hn ((List.prefix_append _ _).isInfix.trans p)
      obtain ⟨b,hb,c,hc,ne⟩ := Finset.one_lt_card.mp pair
      have eq := (List.prefix_of_prefix_length_le (right b hb) (right c hc) (by simp)).eq_of_length (by simp)
      exact ne (by simpa using eq)
    have new (b) (hb : b ∈ extLetters (a :: w) r) (hn : b ∉ extLetters w r) :
        b = a ∧ r <+: w := by
      have he : b :: r <:+: a :: w := by
        rcases memExt.mp hb with h | h
        · exact h
        · exact repeated hw hr hi ((List.infix_cons_iff.mp h).resolve_right (fun h => hn (memExt.mpr (.inr h))))
      exact List.cons_prefix_cons.mp ((List.infix_cons_iff.mp he).resolve_right (fun h => hn (memExt.mpr (.inl h))))
    have sub : extLetters (a :: w) r ⊆ insert a (extLetters w r) := by
      intro b hb
      by_cases h : b ∈ extLetters w r
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert.mpr (.inl (new b hb h).1)
    have mono := swMono (List.suffix_cons a w).isInfix r
    by_cases hh : extLetters (a :: w) r ⊆ extLetters w r
    · exact (Finset.card_le_card hh).trans (ih.trans (Nat.add_le_add_right (Finset.card_le_card mono) 1))
    obtain ⟨b,hb,hn⟩ := Finset.not_subset.mp hh
    obtain ⟨rfl,t,ht⟩ := new b hb hn
    have hext := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem hn] at hext
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (extLetters w r).card by omega)
    cases t with
    | nil =>
      simp at ht
      rcases memExt.mp hc with h | h <;> have := h.length_le <;> simp [← ht] at this
    | cons d t =>
      have pref : r ++ [d] <+: w := ⟨t, by rw [← ht]; simp⟩
      have ne : b ≠ d := by rintro rfl; exact hn (memExt.mpr (.inr pref.isInfix))
      have wide : b :: (r ++ [d]) <:+: b :: w := (List.cons_prefix_cons.mpr ⟨rfl,pref⟩).isInfix
      have no : ¬ sides w r b d := by
        rintro (h | h)
        · exact hn (memExt.mpr (.inl ((List.cons_prefix_cons.mpr ⟨rfl,List.prefix_append _ _⟩).isInfix.trans h)))
        · exact hn (memExt.mpr (.inr ((List.suffix_cons _ _).isInfix.trans h)))
      have strict : switches w r ⊂ switches (b :: w) r := by
        refine ⟨mono, fun bad => ?_⟩
        rcases lt_or_gt_of_ne ne with lt | lt
        · exact no (sw.mp (bad (show (b,d) ∈ switches (b :: w) r from sw.mpr ⟨lt,.inl wide⟩))).2
        · exact no (Or.symm (sw.mp (bad (show (d,b) ∈ switches (b :: w) r from sw.mpr ⟨lt,.inr wide⟩))).2)
      have := Finset.card_lt_card strict
      omega

private def layer (w : List (Fin k)) (n : ℕ) := (palFactors w).filter fun u => u.length = n
private def shortPal (w : List (Fin k)) (n : ℕ) := (palFactors w).filter fun u => u.length ≤ n

private theorem layStep (hw : IsRich w) (n : ℕ) (hn : 1 ≤ n) :
    (layer w (n+2)).card ≤ (layer w n).card + ∑ u ∈ layer w n, (switches w u).card := by
  let D := (layer w n).sigma (fun r => extLetters w r)
  let f : (Σ _ : List (Fin k), Fin k) → List (Fin k) := fun t => t.2 :: (t.1 ++ [t.2])
  have sub : layer w (n+2) ⊆ D.image f := by
    intro p hp
    obtain ⟨hp,hlen⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,_,hr⟩ := memPal.mp hp
    cases p with
    | nil => simp at hlen
    | cons a u =>
      cases he : u.reverse with
      | nil => simp at he; subst u; simp at hlen
      | cons b r =>
        rw [List.reverse_cons, he, List.cons_append] at hr
        obtain ⟨rfl, eq⟩ := List.cons.inj hr
        have hrev : r.reverse = r := by
          rw [← eq, List.reverse_append, List.reverse_singleton, List.singleton_append] at he
          exact (List.cons.inj he).2
        rw [← eq] at hi hlen ⊢
        simp at hlen
        have hir : r <:+: w := (List.infix_cons List.infix_append_left).trans hi
        have hn' : r ≠ [] := List.length_pos_iff.mp (hlen.symm ▸ hn)
        exact Finset.mem_image.mpr ⟨⟨r,b⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨memPal.mpr ⟨hir, hn', hrev⟩,hlen⟩,
            memExt.mpr (.inr ((List.suffix_cons _ _).isInfix.trans hi))⟩, rfl⟩
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_sigma]
  have h := Finset.sum_le_sum (s := layer w n) (fun u hu => extBound hw
    (memPal.mp (Finset.mem_filter.mp hu).1).2.2)
  simpa [Finset.sum_add_distrib, add_comm] using h

private theorem layBudget (hw : IsRich w) (n : ℕ) :
    (layer w n).card ≤ k + ∑ r ∈ (palFactors w).filter (fun r => r.length < n), (switches w r).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 2
    · have sub : layer w n ⊆ Finset.univ.image (List.replicate n) := by
        intro p hp
        obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hp
        obtain ⟨_,hn,hr⟩ := memPal.mp hp
        cases p with
        | nil => contradiction
        | cons a u =>
          refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,?_⟩
          subst n
          cases u with
          | nil => rfl
          | cons b t =>
            simp at hs
            subst t
            simp at hr
            rw [hr.1]; rfl
      have := (Finset.card_le_card sub).trans Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
    let R := (palFactors w).filter fun r => r.length < i
    let U := (palFactors w).filter fun r => r.length < i+2
    have dis : Disjoint R (layer w i) := by
      apply Finset.disjoint_left.mpr
      intro r hr hu
      exact (Finset.mem_filter.mp hr).2.ne (Finset.mem_filter.mp hu).2
    have sub : R ∪ layer w i ⊆ U := by
      intro r hr
      rcases Finset.mem_union.mp hr with h | h <;>
        obtain ⟨hm,hl⟩ := Finset.mem_filter.mp h <;> exact Finset.mem_filter.mpr ⟨hm,by omega⟩
    have total := Finset.sum_le_sum_of_subset (f := fun u => (switches w u).card) sub
    rw [Finset.sum_union dis] at total
    exact (layStep hw i (by omega)).trans ((Nat.add_le_add_right (ih i (by omega)) _).trans
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left total _))

private theorem layBound (hw : IsRich w) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (hi : i ≤ n) :
    (layer w i).card ≤ 9*k*n^2 := by
  have inc : (palFactors w).filter (fun r => r.length < i) ⊆
      (palFactors w).filter (fun r => r.length ≤ n ∧ per r ≤ n) := by
    intro r hr
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp hr
    have := (least_spec (memPal.mp hr).2.1).2.1
    exact Finset.mem_filter.mpr ⟨hr,by omega,by omega⟩
  have sub := Finset.sum_le_sum_of_subset (f := fun r => (switches w r).card) inc
  apply (layBudget hw i).trans
  apply (Nat.add_le_add_left (sub.trans (flanks k w hw n n hn le_rfl)) k).trans
  calc
    _ ≤ k + 4*k*n*(n+1) := by gcongr; omega
    _ ≤ 9*k*n^2 := by
      have : 1 + 4*n*(n+1) ≤ 9*n^2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]

private theorem shortBound (hw : IsRich w) {n : ℕ} (hn : 1 ≤ n) :
    (shortPal w n).card ≤ 9*k*n^3 := by
  have sub : shortPal w n ⊆ (Finset.Icc 1 n).biUnion (layer w) := by
    intro r hr
    obtain ⟨hr,hle⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_biUnion.mpr ⟨r.length, Finset.mem_Icc.mpr
      ⟨List.length_pos_iff.mpr (memPal.mp hr).2.1,hle⟩, Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  have le := (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun i hi => layBound hw hn i (Finset.mem_Icc.mp hi).2)))
  rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at le
  nlinarith

private def oriented (w : List (Fin k)) (n : ℕ) :=
  let U := (factors w).filter fun u => u.length = n
  U ∪ U.image List.reverse

private theorem orientBound (hw : IsRich w) (n : ℕ) :
    (oriented w n).card ≤ 2*(shortPal w n).card + (if n = 0 then 1 else 0) := by
  induction w with
  | nil =>
    by_cases h : n = 0 <;> simp [oriented, factors, h, Finset.filter_singleton, eq_comm]
  | cons a w ih =>
    obtain ⟨hr,p,hp,_⟩ := richStep hw
    specialize ih hr
    let v := (a :: w).take n
    let U := (factors (a :: w)).filter (fun u => u.length = n)
    have hsub : shortPal w n ⊆ shortPal (a :: w) n :=
      Finset.filter_subset_filter _ (palMono (List.suffix_cons _ _).isInfix)
    have step (u) (hu : u ∈ U) : (u ∈ oriented w n ∧ u.reverse ∈ oriented w n) ∨
        (u = v ∧ p.length ≤ n) := by
      obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hu
      by_cases h : u <:+: w
      · have hm : u ∈ (factors w).filter (fun t => t.length = n) :=
          Finset.mem_filter.mpr ⟨memFactor.mpr h,hl⟩
        exact .inl ⟨Finset.mem_union_left _ hm, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)⟩
      have pref := (List.infix_cons_iff.mp (memFactor.mp hu)).resolve_right h
      by_cases hp' : p.length ≤ n
      · exact .inr ⟨by simpa [hl] using List.prefix_iff_eq_take.mp pref,hp'⟩
      obtain ⟨pp,_,pal,_⟩ := newPrefix hp
      have lt : u.length < p.length := by omega
      have hi := freshPrefix pp pal (List.prefix_of_prefix_length_le pref pp lt.le) lt
      have hm : u.reverse ∈ (factors w).filter (fun t => t.length = n) :=
        Finset.mem_filter.mpr ⟨memFactor.mpr hi, by simpa using hl⟩
      exact .inl ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hm,List.reverse_reverse _⟩),
        Finset.mem_union_left _ hm⟩
    have inc : oriented (a :: w) n ⊆ oriented w n ∪ (if p.length ≤ n then {v,v.reverse} else ∅) := by
      intro u hu
      rcases Finset.mem_union.mp hu with h | h
      · rcases step _ h with h' | ⟨rfl,hle⟩
        · exact Finset.mem_union_left _ h'.1
        · exact Finset.mem_union_right _ (by simp [hle])
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
        rcases step _ ht with h' | ⟨rfl,hle⟩
        · exact Finset.mem_union_left _ h'.2
        · exact Finset.mem_union_right _ (by simp [hle])
    have le := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
    split at le
    · rename_i h
      have lt := Finset.card_lt_card (show shortPal w n ⊂ shortPal (a :: w) n from
        ⟨hsub,fun bad => (Finset.mem_sdiff.mp hp).2
          (Finset.mem_filter.mp (bad (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩))).1⟩)
      have pair : ({v,v.reverse} : Finset _).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      omega
    · rw [Finset.card_empty] at le
      have := Finset.card_le_card hsub
      omega

private theorem finiteBounds (hw : IsRich w) {n : ℕ} (hn : 1 ≤ n) :
    (palCount w n : ℝ) ≤ 18 * k * (n : ℝ)^2 ∧ (facCount w n : ℝ) ≤ 18 * k * (n : ℝ)^3 := by
  have hP : palCount w n ≤ 18*k*n^2 := by
    have sub : (factors w).filter (fun u => u.length = n ∧ u.reverse = u) ⊆ layer w n := by
      intro u hu
      obtain ⟨hi,hl,hp⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨memPal.mpr ⟨memFactor.mp hi,List.length_pos_iff.mp (by omega),hp⟩,hl⟩
    exact (Finset.card_le_card sub).trans ((layBound hw hn n le_rfl).trans (by nlinarith))
  have hF : facCount w n ≤ 18*k*n^3 := by
    have inc : (factors w).filter (fun u => u.length = n) ⊆ oriented w n := Finset.subset_union_left
    have h := (Finset.card_le_card inc).trans (orientBound hw n)
    rw [if_neg (by omega), Nat.add_zero] at h
    exact h.trans ((Nat.mul_le_mul_left 2 (shortBound hw hn)).trans (by nlinarith))
  exact ⟨by exact_mod_cast hP, by exact_mod_cast hF⟩

private theorem prefixCaptures (x : ℕ → Fin k) (n : ℕ) :
    ∃ N, ∀ i : ℕ, List.ofFn (fun j : Fin n => x (i + j)) <:+: List.ofFn (fun j : Fin N => x j) := by
  classical
  let atPos (i : ℕ) (j : Fin n) := x (i+j)
  have witness (f : Fin n → Fin k) : ∃ i, (∃ j, atPos j = f) → atPos i = f := by
    by_cases h : ∃ j, atPos j = f
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose first spec using witness
  let N := (∑ f, first f) + n
  refine ⟨N, ?_⟩
  intro i
  let j := first (atPos i)
  have le : j + n ≤ N := Nat.add_le_add_right (Finset.single_le_sum (f := first)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)) _
  change List.ofFn (atPos i) <:+: _
  have eq : atPos j = atPos i := spec _ ⟨i,rfl⟩
  rw [← eq, show N = j+n+(N-(j+n)) from (Nat.add_sub_of_le le).symm]
  rw [List.ofFn_add, List.ofFn_add]
  exact List.infix_append _ _ _

end

theorem solution : ∃ C : ℝ, 0 < C ∧
    (∀ (k : ℕ) (w : List (Fin k)), IsRich w → ∀ n : ℕ, 1 ≤ n →
      (palCount w n : ℝ) ≤ C * k * (n : ℝ) ^ 2 ∧ (facCount w n : ℝ) ≤ C * k * (n : ℝ) ^ 3) ∧
    (∀ (k : ℕ) (w : ℕ → Fin k), (∀ N : ℕ, IsRich (List.ofFn (fun i : Fin N => w i))) →
      ∀ n : ℕ, 1 ≤ n →
      ((Set.ncard {u : List (Fin k) | u.reverse = u ∧
          ∃ i : ℕ, u = List.ofFn (fun j : Fin n => w (i + j))} : ℕ) : ℝ) ≤ C * k * (n : ℝ) ^ 2 ∧
      ((Set.ncard {u : List (Fin k) |
          ∃ i : ℕ, u = List.ofFn (fun j : Fin n => w (i + j))} : ℕ) : ℝ) ≤ C * k * (n : ℝ) ^ 3) := by
  refine ⟨18, by norm_num, fun _ _ hw _ hn => finiteBounds hw hn, ?_⟩
  intro k w hw n hn
  obtain ⟨N,hN⟩ := prefixCaptures w n
  let v := List.ofFn (fun j : Fin N => w j)
  have h := finiteBounds (hw N) hn
  constructor
  · refine le_trans ?_ h.1
    have sub : {u : List (Fin k) | u.reverse = u ∧
        ∃ i : ℕ, u = List.ofFn (fun j : Fin n => w (i + j))} ⊆
        ↑((factors v).filter (fun u => u.length = n ∧ u.reverse = u)) := by
      rintro u ⟨hu,i,rfl⟩
      exact Finset.mem_filter.mpr ⟨memFactor.mpr (hN i),List.length_ofFn,hu⟩
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset] at le
    exact Nat.cast_le.mpr le
  · refine le_trans ?_ h.2
    have sub : {u : List (Fin k) | ∃ i : ℕ, u = List.ofFn (fun j : Fin n => w (i + j))} ⊆
        ↑((factors v).filter (fun u => u.length = n)) := by
      rintro u ⟨i,rfl⟩
      exact Finset.mem_filter.mpr ⟨memFactor.mpr (hN i),List.length_ofFn⟩
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset] at le
    exact Nat.cast_le.mpr le
