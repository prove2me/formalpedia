-- Prove2me | solution 1 for ForgetAlt.ec_double_paths_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:17.284282+00:00
-- url     : https://prove2.me/submissions/c5f4780f-9582-4bb0-88ad-e783d7e50d7a

import Mathlib
import Definitions.hex_4a.hex_07.Def_ForgetAlt_DoublePathABD
open BergeMatching.Core
namespace ForgetAlt.ST
open ForgetAlt
section lists
variable {α : Type}
theorem chain_getElem {R : α → α → Prop} : ∀ {l : List α}, l.IsChain R →
    ∀ {i : ℕ} {a b : α}, l[i]? = some a → l[i+1]? = some b → R a b
  | [], _, _, _, _, ha, _ => by simp at ha
  | [_], _, _, _, _, _, hb => by simp at hb
  | x :: y :: t, h, i, a, b, ha, hb => by
    rw [List.isChain_cons_cons] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
      subst ha; subst hb; exact h.1
    | succ i =>
      exact chain_getElem h.2 (by simpa using ha) (by simpa using hb)
theorem chain_of_getElem {R : α → α → Prop} : ∀ {l : List α},
    (∀ (i : ℕ) (a b : α), l[i]? = some a → l[i+1]? = some b → R a b) → l.IsChain R
  | [], _ => List.IsChain.nil
  | [x], _ => List.IsChain.singleton x
  | x :: y :: t, h => by
    rw [List.isChain_cons_cons]
    exact ⟨h 0 x y rfl rfl, chain_of_getElem fun i a b ha hb =>
      h (i+1) a b (by simpa using ha) (by simpa using hb)⟩
theorem chain_mem {R : α → α → Prop} {l : List α} (h : l.IsChain R) :
    l.IsChain (fun a b => R a b ∧ a ∈ l ∧ b ∈ l) :=
  chain_of_getElem fun _ _ _ ha hb =>
    ⟨chain_getElem h ha hb, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩
def Cross (S : α → Prop) (r q : α) (a b : α) : Prop :=
  (S a ∧ ¬ S b → a = r ∧ b = q) ∧ (¬ S a ∧ S b → a = q ∧ b = r)
theorem cross_enter (S : α → Prop) (r q : α) : ∀ (l : List α) (x : α),
    (x :: l).IsChain (Cross S r q) → ¬ S x → (∃ w ∈ l, S w) → r ∈ l
  | [], _, _, _, ⟨_, hw, _⟩ => by simp at hw
  | b :: l, x, h, hx, ⟨w, hw, hSw⟩ => by
    rw [List.isChain_cons_cons] at h
    by_cases hb : S b
    · exact (h.1.2 ⟨hx, hb⟩).2 ▸ List.mem_cons_self
    · have hw' : w ∈ l := by
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact absurd hSw hb
        · exact hw'
      exact List.mem_cons_of_mem _ (cross_enter S r q l b h.2 hb ⟨w, hw', hSw⟩)
theorem cross_in (S : α → Prop) (r q : α) : ∀ (l : List α) (a : α),
    (a :: l).IsChain (Cross S r q) → S a → r ∉ l → q ∉ a :: l → ∀ b ∈ l, S b
  | [], _, _, _, _, _, _, hb => by simp at hb
  | b :: l, a, h, ha, hr, hq, c, hc => by
    rw [List.isChain_cons_cons] at h
    have hSb : S b := by
      by_contra hb
      have := (h.1.1 ⟨ha, hb⟩).2
      exact hq (this ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hSb
    · exact cross_in S r q l b h.2 hSb (fun h' => hr (List.mem_cons_of_mem _ h'))
        (fun h' => hq (List.mem_cons_of_mem _ h')) c hc
theorem cross_out (S : α → Prop) (r q : α) : ∀ (l : List α) (x : α),
    (x :: l).IsChain (Cross S r q) → (x :: l).Nodup → ¬ S x → (∃ w ∈ l, S w) →
    ∀ y, (x :: l).getLast? = some y → S y
  | [], _, _, _, _, ⟨_, hw, _⟩ => by simp at hw
  | b :: l, x, h, hnd, hx, ⟨w, hw, hSw⟩ => by
    rw [List.isChain_cons_cons] at h
    intro y hy
    rw [List.getLast?_cons_cons] at hy
    by_cases hb : S b
    · obtain ⟨hxq, hbr⟩ := h.1.2 ⟨hx, hb⟩
      have hnd' := hnd
      rw [List.nodup_cons] at hnd
      have hall := cross_in S r q l b h.2 hb
        (by rw [← hbr]; exact (List.nodup_cons.1 hnd.2).1) (by rw [← hxq]; exact hnd.1)
      rcases List.mem_cons.1 (List.mem_of_getLast? hy) with rfl | hy'
      · exact hb
      · exact hall y hy'
    · have hw' : w ∈ l := by
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact absurd hSw hb
        · exact hw'
      exact cross_out S r q l b h.2 (List.nodup_cons.1 hnd).2 hb ⟨w, hw', hSw⟩ y hy
end lists
section walks
variable {W : Type}
theorem walk_concat_decomp {G : SimpleGraph W} {u v : W} (huv : u ≠ v) (p : G.Walk u v) :
    ∃ (w : W) (q : G.Walk u w) (h : G.Adj w v), p = q.concat h := by
  have hp : p = p.reverse.reverse := p.reverse_reverse.symm
  generalize hr : p.reverse = r at hp
  cases r with
  | nil => exact (huv rfl).elim
  | cons h q =>
    exact ⟨_, q.reverse, h.symm, by
      rw [hp, SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.concat_eq_append]⟩
theorem walk_chain {G : SimpleGraph W} : ∀ {u v : W} (p : G.Walk u v),
    p.support.IsChain (fun a b => G.Adj a b ∧ s(a, b) ∈ p.edges)
  | _, _, .nil => List.IsChain.singleton _
  | _, _, .cons h p => by
    rw [SimpleGraph.Walk.support_cons, p.support_eq_cons, List.isChain_cons_cons]
    refine ⟨⟨h, by simp⟩, ?_⟩
    rw [← p.support_eq_cons]
    exact (walk_chain p).imp fun a b hab => ⟨hab.1, by simp [hab.2]⟩
end walks
variable {V : Type}
@[simp] theorem parT_orig (par : ExtV V → ExtV V) (a : V) : parT par (.orig a) = par (.orig a) := rfl
@[simp] theorem parT_aux (par : ExtV V → ExtV V) (a : V) : parT par (.aux a) = par (.aux a) := rfl
@[simp] theorem parT_f (par : ExtV V → ExtV V) : parT par .f = .f := rfl
theorem iter_parT_f (par : ExtV V → ExtV V) : ∀ n, (parT par)^[n] .f = .f
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply, parT_f, iter_parT_f par n]
theorem altPath_of_concat {G : SimpleGraph V} {M : G.Subgraph} {a b c : ExtV V}
    {q : (extGraph G M).Walk c a} {h : (extGraph G M).Adj a b}
    (hq : IsAltPath (extMatching G M) (q.concat h)) : IsAltPath (extMatching G M) q := by
  obtain ⟨hp, ht, hc⟩ := hq
  rw [SimpleGraph.Walk.concat_eq_append] at hp ht
  rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append] at hc
  exact ⟨hp.of_append_left, ht.of_append_left, hc.left_of_append⟩
theorem dist_le {G : SimpleGraph V} {M : G.Subgraph} {x : ExtV V}
    (p : (extGraph G M).Walk .f x) (hp : IsAltPath (extMatching G M) p) :
    dist G M (parityOf p.length) x ≤ p.length :=
  iInf₂_le p ⟨hp, rfl⟩
theorem distA_le_dist (G : SimpleGraph V) (M : G.Subgraph) (θ : Parity) (x : ExtV V) :
    distA G M x ≤ dist G M θ x := by
  cases θ
  · exact min_le_left _ _
  · exact min_le_right _ _
theorem distA_le_walk {G : SimpleGraph V} {M : G.Subgraph} {x : ExtV V}
    (p : (extGraph G M).Walk .f x) (hp : IsAltPath (extMatching G M) p) :
    distA G M x ≤ p.length :=
  (distA_le_dist G M _ x).trans (dist_le p hp)
theorem cand_spec {G : SimpleGraph V} {M : G.Subgraph} {u u' : ExtV V}
    (h : u' ∈ candParents G M u) : distA G M u' + 1 ≤ distA G M u ∧ Reach G M u' := by
  obtain ⟨q, h, halt, -, hlen⟩ := h
  have h1 : distA G M u' ≤ q.length := distA_le_walk q (altPath_of_concat halt)
  rw [SimpleGraph.Walk.length_concat] at hlen
  refine ⟨?_, lt_of_le_of_lt h1 (ENat.natCast_lt_top _)⟩
  rw [← hlen]; push_cast; exact add_le_add_left h1 1
theorem reach_f (G : SimpleGraph V) (M : G.Subgraph) : Reach G M .f := by
  have : distA G M .f ≤ (SimpleGraph.Walk.nil : (extGraph G M).Walk .f .f).length :=
    distA_le_walk _ ⟨SimpleGraph.Walk.IsPath.nil, SimpleGraph.Walk.IsTrail.nil, by simp⟩
  exact lt_of_le_of_lt this (ENat.natCast_lt_top _)
theorem adj_f_aux {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    (extGraph G M).Adj .f (.aux u) := hu
theorem adj_aux_orig {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    (extGraph G M).Adj (.aux u) (.orig u) := ⟨rfl, hu⟩
theorem distA_aux_le {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    distA G M (.aux u) ≤ 1 := by
  have hp : (SimpleGraph.Walk.cons (adj_f_aux (G := G) hu) SimpleGraph.Walk.nil).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff]
  have := distA_le_walk _ ⟨hp, hp.isTrail, by simp⟩
  simpa using this
theorem distA_orig_le {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    distA G M (.orig u) ≤ 2 := by
  have hp : (SimpleGraph.Walk.cons (adj_f_aux (G := G) hu)
      (SimpleGraph.Walk.cons (adj_aux_orig hu) SimpleGraph.Walk.nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff]
  have := distA_le_walk _ ⟨hp, hp.isTrail, by simpa [extMatching] using hu⟩
  simpa using this
theorem reach_free {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    Reach G M (.orig u) :=
  lt_of_le_of_lt (distA_orig_le hu) (by decide)
theorem reach_free_aux {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    Reach G M (.aux u) :=
  lt_of_le_of_lt (distA_aux_le hu) (by decide)
theorem two_le_len {G : SimpleGraph V} {M : G.Subgraph} {b : V}
    (p : (extGraph G M).Walk .f (.orig b)) : 2 ≤ p.length := by
  cases p with
  | cons h p' =>
    rename_i x
    cases x with
    | f => exact (h : False).elim
    | orig a => exact (h : False).elim
    | aux w =>
      cases p' with
      | cons h' p'' => simp [SimpleGraph.Walk.length_cons]
theorem cand_orig_free {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u)
    {x : ExtV V} (hx : x ∈ candParents G M (.orig u)) : x = .aux u := by
  obtain ⟨q, h, -, -, hlen⟩ := hx
  have h2 := distA_orig_le (G := G) hu
  rw [← hlen, SimpleGraph.Walk.length_concat] at h2
  cases x with
  | f => exact (h : False).elim
  | orig a =>
    have := two_le_len q
    exact absurd h2 (by norm_cast; omega)
  | aux w => obtain ⟨rfl, -⟩ := h; rfl
theorem cand_aux_free {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u)
    {x : ExtV V} (hx : x ∈ candParents G M (.aux u)) : x = .f := by
  obtain ⟨q, h, -, -, hlen⟩ := hx
  have h2 := distA_aux_le (G := G) hu
  rw [← hlen, SimpleGraph.Walk.length_concat] at h2
  cases x with
  | f => rfl
  | orig a =>
    have := two_le_len q
    exact absurd h2 (by norm_cast; omega)
  | aux w => exact (h : False).elim
theorem par_orig_free {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u : V} (hu : IsNeutral M u) : par (.orig u) = .aux u :=
  cand_orig_free hu (hT _ (by simp) (reach_free hu))
theorem par_aux_free {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u : V} (hu : IsNeutral M u) : par (.aux u) = .f :=
  cand_aux_free hu (hT _ (by simp) (reach_free_aux hu))
theorem iter_free {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u : V} (hu : IsNeutral M u) :
    ∀ (n : ℕ) (x : V), (parT par)^[n] (.orig u) = .orig x → n = 0 ∧ x = u
  | 0, x, h => ⟨rfl, (ExtV.orig.inj h).symm⟩
  | 1, x, h => by
    simp only [Function.iterate_one, parT_orig, par_orig_free hT hu] at h
    exact absurd h (by simp)
  | n + 2, x, h => by
    have h2 : (parT par)^[2] (ExtV.orig u) = .f := by
      show parT par (parT par (.orig u)) = .f
      simp [par_orig_free hT hu, par_aux_free hT hu]
    rw [Function.iterate_add_apply, h2, iter_parT_f] at h
    exact absurd h (by simp)
theorem free_root_unique {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u₁ u₂ : V} (h₁ : IsNeutral M u₁) (h₂ : IsNeutral M u₂)
    {w : ExtV V} (hw₁ : InSubtree G M par (.orig u₁) w)
    (hw₂ : InSubtree G M par (.orig u₂) w) : u₁ = u₂ := by
  obtain ⟨-, k₁, hk₁⟩ := hw₁
  obtain ⟨-, k₂, hk₂⟩ := hw₂
  rcases le_total k₁ k₂ with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, Function.iterate_add_apply, hk₁] at hk₂
    exact ((iter_free hT h₁ m u₂ hk₂).2).symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, Function.iterate_add_apply, hk₂] at hk₁
    exact (iter_free hT h₂ m u₁ hk₁).2
theorem rootFree_eq {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u : V} (hu : IsNeutral M u) {w : ExtV V}
    (hw : InSubtree G M par (.orig u) w) : rootFree G M par w = .orig u := by
  have h : ∃ u' : V, IsNeutral M u' ∧ InSubtree G M par (.orig u') w := ⟨u, hu, hw⟩
  unfold rootFree
  rw [dif_pos h]
  rw [free_root_unique hT h.choose_spec.1 hu h.choose_spec.2 hw]
theorem dist_alpha (G : SimpleGraph V) (M : G.Subgraph) (v : ExtV V) :
    dist G M (alpha G M v) v = distA G M v := by
  unfold alpha distA
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm
theorem exists_opt_walk {G : SimpleGraph V} {M : G.Subgraph} {v : ExtV V} (hv : Reach G M v) :
    ∃ p : (extGraph G M).Walk .f v, IsAltPath (extMatching G M) p ∧
      parityOf p.length = alpha G M v ∧ (p.length : ℕ∞) = distA G M v := by
  classical
  have hex : ∃ n, ∃ p : (extGraph G M).Walk .f v, IsAltPath (extMatching G M) p ∧
      parityOf p.length = alpha G M v ∧ p.length = n := by
    by_contra hne
    have : dist G M (alpha G M v) v = ⊤ := by
      apply top_le_iff.1
      exact le_iInf₂ fun p hp => absurd ⟨p.length, p, hp.1, hp.2, rfl⟩ hne
    rw [dist_alpha] at this
    exact (ne_of_lt hv) this
  obtain ⟨p, hp1, hp2, hp3⟩ := Nat.find_spec hex
  refine ⟨p, hp1, hp2, ?_⟩
  rw [← dist_alpha]
  apply le_antisymm
  · exact le_iInf₂ fun p' hp' => by
      rw [hp3]; exact Nat.cast_le.mpr (Nat.find_min' hex ⟨p', hp'.1, hp'.2, rfl⟩)
  · exact hp2 ▸ dist_le p hp1
theorem cand_nonempty {G : SimpleGraph V} {M : G.Subgraph} {v : ExtV V} (hvf : v ≠ .f)
    (hv : Reach G M v) : (candParents G M v).Nonempty := by
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_opt_walk hv
  obtain ⟨w, q, h, rfl⟩ := walk_concat_decomp (Ne.symm hvf) p
  exact ⟨w, q, h, hp1, hp2, hp3⟩
def Next (L : List (List V)) (a b : V) : Prop :=
  ∃ l ∈ L, ∃ i : ℕ, l[i]? = some a ∧ l[i+1]? = some b
theorem next_unique {L : List (List V)} (hnd : ∀ l ∈ L, l.Nodup)
    (hdisj : L.Pairwise List.Disjoint) {a b b' : V} (h : Next L a b) (h' : Next L a b') :
    b = b' := by
  obtain ⟨l, hl, i, hi, hi1⟩ := h
  obtain ⟨l', hl', i', hi', hi1'⟩ := h'
  have hll : l = l' := by
    by_contra hne
    have : Std.Symm (@List.Disjoint V) := ⟨fun _ _ h => h.symm⟩
    have : List.Disjoint l l' := hdisj.forall hl hl' hne
    exact this (List.mem_of_getElem? hi) (List.mem_of_getElem? hi')
  subst hll
  obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.1 hi'
  have : i = i' := ((hnd l hl).getElem_inj_iff).1 (h1'.trans h2'.symm)
  subst this
  rw [hi1] at hi1'
  exact Option.some.inj hi1'
noncomputable def dfltPar (G : SimpleGraph V) (M : G.Subgraph) (x : ExtV V) : ExtV V :=
  open Classical in if h : (candParents G M x).Nonempty then h.some else x
theorem dfltPar_mem {G : SimpleGraph V} {M : G.Subgraph} {v : ExtV V} (hvf : v ≠ .f)
    (hv : Reach G M v) : dfltPar G M v ∈ candParents G M v := by
  unfold dfltPar
  rw [dif_pos (cand_nonempty hvf hv)]
  exact (cand_nonempty hvf hv).some_mem
noncomputable def famPar (G : SimpleGraph V) (M : G.Subgraph) (L : List (List V)) :
    ExtV V → ExtV V
  | .orig a => open Classical in
      if h : ∃ b, Next L a b then .orig h.choose else dfltPar G M (.orig a)
  | x => dfltPar G M x
theorem famPar_isABT (G : SimpleGraph V) (M : G.Subgraph) (L : List (List V))
    (hch : ∀ l ∈ L, l.IsChain (h0Adj G M)) : IsABT G M (famPar G M L) := by
  intro v hvf hv
  cases v with
  | f => exact absurd rfl hvf
  | orig a =>
    simp only [famPar]
    split_ifs with h
    · obtain ⟨l, hl, i, hi, hi1⟩ := h.choose_spec
      exact (chain_getElem (hch l hl) hi hi1).2
    · exact dfltPar_mem hvf hv
  | aux a => exact dfltPar_mem hvf hv
theorem famPar_next (G : SimpleGraph V) (M : G.Subgraph) (L : List (List V))
    (hnd : ∀ l ∈ L, l.Nodup) (hdisj : L.Pairwise List.Disjoint) {a b : V}
    (hab : Next L a b) : famPar G M L (.orig a) = .orig b := by
  have h : ∃ b', Next L a b' := ⟨b, hab⟩
  simp only [famPar]
  rw [dif_pos h, next_unique hnd hdisj h.choose_spec hab]
theorem famPar_respects (G : SimpleGraph V) (M : G.Subgraph) (L : List (List V))
    (hnd : ∀ l ∈ L, l.Nodup) (hdisj : L.Pairwise List.Disjoint) {l : List V} (hl : l ∈ L) :
    RespectsPath (famPar G M L) (l.map .orig) := by
  unfold RespectsPath
  rw [List.isChain_map]
  exact chain_of_getElem fun i a b ha hb => famPar_next G M L hnd hdisj ⟨l, hl, i, ha, hb⟩
theorem exists_ABT_respecting (G : SimpleGraph V) (M : G.Subgraph) (L : List (List V))
    (hnd : ∀ l ∈ L, l.Nodup) (hch : ∀ l ∈ L, l.IsChain (h0Adj G M))
    (hdisj : L.Pairwise List.Disjoint) :
    ∃ par, IsABT G M par ∧ ∀ l ∈ L, RespectsPath par (l.map .orig) :=
  ⟨famPar G M L, famPar_isABT G M L hch, fun _ hl => famPar_respects G M L hnd hdisj hl⟩
theorem reach_head {G : SimpleGraph V} {M : G.Subgraph} {y : V} {P : List V}
    (hP : IsH0PathToU G M y P) : Reach G M (.orig y) := by
  obtain ⟨⟨-, -, hch⟩, hh, u, hu, hneu⟩ := hP
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hh
  cases t with
  | nil =>
    simp at hu
    subst hu
    exact reach_free hneu
  | cons b t =>
    rw [List.isChain_cons_cons] at hch
    exact hch.1.1
theorem respect_iter {par : ExtV V → ExtV V} {y : V} {P : List V}
    (hR : RespectsPath par (P.map .orig)) (hh : P.head? = some y) :
    ∀ (i : ℕ) (a : V), P[i]? = some a → (parT par)^[i] (.orig y) = .orig a
  | 0, a, ha => by
    rw [List.head?_eq_getElem?, ha] at hh
    cases hh; rfl
  | i + 1, a, ha => by
    have hi : i < P.length := by
      have := (List.getElem?_eq_some_iff.1 ha).1; omega
    have ih := respect_iter hR hh i P[i] (List.getElem?_eq_getElem hi)
    rw [Function.iterate_succ_apply', ih, parT_orig]
    exact chain_getElem hR (i := i) (by simp [hi]) (by simp [ha])
theorem inSubtree_of_path {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    {y u : V} {P : List V} (hR : RespectsPath par (P.map .orig)) (hy : Reach G M (.orig y))
    (hh : P.head? = some y) (hl : P.getLast? = some u) :
    InSubtree G M par (.orig u) (.orig y) := by
  rw [List.getLast?_eq_getElem?] at hl
  exact ⟨hy, _, respect_iter hR hh _ u hl⟩
end ForgetAlt.ST
namespace ForgetAlt.ST
open ForgetAlt
theorem ec_fwd {V : Type} {G : SimpleGraph V} {M : G.Subgraph} {d : List V × List V × V × V}
    (h : IsDoublePathABD G M (InEc G M) d) : IsDoublePathABD G M (InEstar G M) d := by
  obtain ⟨⟨hcrit, hvol⟩, hP, hQ, hdisj⟩ := h
  refine ⟨⟨hcrit, hvol, ?_⟩, hP, hQ, hdisj⟩
  obtain ⟨u, hPl, hu⟩ := hP.2.2
  obtain ⟨u', hQl, hu'⟩ := hQ.2.2
  obtain ⟨par, hT, hresp⟩ := exists_ABT_respecting G M [d.1, d.2.1]
    (by simp [hP.1.2.1, hQ.1.2.1]) (by simp [hP.1.2.2, hQ.1.2.2]) (by simpa using hdisj)
  refine ⟨par, hT, .orig d.2.2.1, .orig d.2.2.2, rfl, u, u', ?_, hu, hu', ?_, ?_⟩
  · rintro rfl; exact hdisj (List.mem_of_getLast? hPl) (List.mem_of_getLast? hQl)
  · exact inSubtree_of_path (hresp _ (by simp)) (reach_head hP) hP.2.1 hPl
  · exact inSubtree_of_path (hresp _ (by simp)) (reach_head hQ) hQ.2.1 hQl
end ForgetAlt.ST
open ForgetAlt BergeMatching.Core
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsMatching) (hA : HasAugPath M) (d : List V × List V × V × V) :
    IsDoublePathABD G M (InEc G M) d ↔ IsDoublePathABD G M (InEstar G M) d :=
  ⟨ForgetAlt.ST.ec_fwd, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩⟩
