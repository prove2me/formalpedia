-- Prove2me | solution 1 for ForgetAlt.lemma_3_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:13:17.451754+00:00
-- url     : https://prove2.me/submissions/2e777769-a766-4a0d-a4de-87c9983229bf

import Mathlib
import Definitions.hex_4a.hex_07.Def_ForgetAlt_DoublePathABD
import Theorems.hex_5a.hex_1e.Thm_ForgetAlt_lemma_3_8
import Theorems.hex_77.hex_cf.Thm_ForgetAlt_lemma_3_3
import Theorems.hex_50.hex_d2.Thm_ForgetAlt_lemma_3_1_paths

namespace ForgetAlt.PD313

open ForgetAlt BergeMatching.Core

section lists
variable {α : Type}

def Next (l : List α) (a b : α) : Prop := ∃ s t, l = s ++ a :: b :: t

theorem next_mem {l : List α} {a b : α} (h : Next l a b) : a ∈ l ∧ b ∈ l := by
  obtain ⟨s, t, rfl⟩ := h
  simp

theorem next_chain {R : α → α → Prop} {l : List α} (hl : l.IsChain R) {a b : α}
    (h : Next l a b) : R a b := by
  obtain ⟨s, t, rfl⟩ := h
  have := hl.right_of_append
  exact (List.isChain_cons_cons.mp this).1

theorem pos_unique {a : α} : ∀ (s s' t t' : List α), (s ++ a :: t).Nodup →
    s ++ a :: t = s' ++ a :: t' → t = t'
  | [], [], t, t', _, h => by simpa using h
  | [], c :: s', t, t', hn, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.nil_append, List.nodup_cons] at hn
      exact absurd (by simp) hn.1
  | c :: s, [], t, t', hn, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [List.cons_append, List.nodup_cons] at hn
      exact absurd (by simp) hn.1
  | c :: s, c' :: s', t, t', hn, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      rw [List.cons_append] at hn
      exact pos_unique s s' t t' (List.nodup_cons.mp hn).2 h.2

theorem next_unique {l : List α} (hl : l.Nodup) {a b b' : α} (h : Next l a b)
    (h' : Next l a b') : b = b' := by
  obtain ⟨s, t, rfl⟩ := h
  obtain ⟨s', t', e⟩ := h'
  have := pos_unique s s' _ _ hl e
  simp only [List.cons.injEq] at this
  exact this.1

theorem mem_split_last {l : List α} {v : α} (hv : v ∈ l) :
    (∃ w, Next l v w) ∨ l.getLast? = some v := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hv
  cases t with
  | nil => right; simp
  | cons w t => left; exact ⟨w, s, t, rfl⟩

end lists

variable {V : Type} (G : SimpleGraph V) (M : G.Subgraph)

theorem dist_attained (θ : Parity) (x : ExtV V) (h : dist G M θ x < ⊤) :
    ∃ p : (extGraph G M).Walk .f x,
      (IsAltPath (extMatching G M) p ∧ parityOf p.length = θ) ∧
        (p.length : ℕ∞) = dist G M θ x := by
  classical
  have hex : ∃ n : ℕ, ∃ p : (extGraph G M).Walk .f x,
      (IsAltPath (extMatching G M) p ∧ parityOf p.length = θ) ∧ p.length = n := by
    by_contra hne
    push_neg at hne
    have : dist G M θ x = ⊤ := by
      unfold dist
      refine le_antisymm le_top (le_iInf₂ (fun p hp => ?_))
      exact absurd rfl (hne _ p hp)
    rw [this] at h
    exact lt_irrefl _ h
  obtain ⟨p, hp, hlen⟩ := Nat.find_spec hex
  refine ⟨p, hp, le_antisymm ?_ ?_⟩
  · unfold dist
    refine le_iInf₂ (fun q hq => ?_)
    rw [hlen]
    exact_mod_cast Nat.find_min' hex ⟨q, hq, rfl⟩
  · unfold dist
    exact iInf₂_le p hp

theorem distA_eq (x : ExtV V) : distA G M x = dist G M (alpha G M x) x := by
  unfold distA alpha
  split_ifs with h
  · exact min_eq_left h.le
  · exact min_eq_right (not_lt.mp h)

theorem cand_nonempty {x : ExtV V} (hx : Reach G M x) (hxf : x ≠ .f) :
    ∃ c, c ∈ candParents G M x := by
  have h1 : dist G M (alpha G M x) x < ⊤ := by rw [← distA_eq]; exact hx
  obtain ⟨p, hp, hlen⟩ := dist_attained G M _ x h1
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hxf)
  refine ⟨p.penultimate, p.dropLast, p.adj_penultimate hnil, ?_⟩
  rw [SimpleGraph.Walk.concat_dropLast]
  exact ⟨hp.1, hp.2, by rw [hlen, distA_eq]⟩

theorem cand_adj {x c : ExtV V} (hc : c ∈ candParents G M x) : (extGraph G M).Adj c x := by
  obtain ⟨q, h, _⟩ := hc
  exact h

variable {G M} [Finite V]

theorem h0_dec (hM : M.IsMatching) {a b : V} (h : h0Adj G M a b) :
    distA G M (.orig b) < distA G M (.orig a) :=
  (lemma_3_3 G M hM _ h.1).1 _ h.2

theorem h0_reach (hM : M.IsMatching) {a b : V} (h : h0Adj G M a b) : Reach G M (.orig b) :=
  lt_trans (h0_dec hM h) h.1

theorem h0_acyc (hM : M.IsMatching) : ∀ a, ¬ Relation.TransGen (h0Adj G M) a a := by
  have key : ∀ a b, Relation.TransGen (h0Adj G M) a b →
      distA G M (.orig b) < distA G M (.orig a) := by
    intro a b h
    induction h with
    | single h => exact h0_dec hM h
    | tail _ h ih => exact lt_trans (h0_dec hM h) ih
  intro a h
  exact lt_irrefl _ (key a a h)

theorem sink_cand {s : V} (hs : Reach G M (.orig s)) (hsk : IsSink (h0Adj G M) s) {c : ExtV V}
    (hc : c ∈ candParents G M (.orig s)) : c = .aux s ∧ IsNeutral M s := by
  have hadj := cand_adj G M hc
  cases c with
  | f => exact absurd hadj (by simp [extGraph, extAdj])
  | orig b => exact absurd ⟨hs, hc⟩ (hsk b)
  | aux w =>
    have h2 : w = s ∧ IsNeutral M w := hadj
    obtain ⟨rfl, h⟩ := h2
    exact ⟨rfl, h⟩

theorem reach_chain (hM : M.IsMatching) : ∀ (l : List V) (a : V), (a :: l).IsChain (h0Adj G M) →
    Reach G M (.orig a) → ∀ v ∈ a :: l, Reach G M (.orig v)
  | [], a, _, ha, v, hv => by simp at hv; subst hv; exact ha
  | b :: l, a, hc, ha, v, hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ha
      · have hab := (List.isChain_cons_cons.mp hc)
        exact reach_chain hM l b hab.2 (h0_reach hM hab.1) v hv

/-- default parent: a candidate parent if one exists. -/
noncomputable def dflt (G : SimpleGraph V) (M : G.Subgraph) (x : ExtV V) : ExtV V :=
  open Classical in if h : ∃ c, c ∈ candParents G M x then h.choose else .f

theorem dflt_mem {x : ExtV V} (hx : Reach G M x) (hxf : x ≠ .f) : dflt G M x ∈ candParents G M x := by
  unfold dflt
  rw [dif_pos (cand_nonempty G M hx hxf)]
  exact (cand_nonempty G M hx hxf).choose_spec

/-- the parent function along two lists. -/
noncomputable def par (G : SimpleGraph V) (M : G.Subgraph) (Y Z : List V) : ExtV V → ExtV V
  | .orig v => open Classical in
      if h : ∃ w, Next Y v w ∨ Next Z v w then .orig h.choose else dflt G M (.orig v)
  | x => dflt G M x

theorem par_next {Y Z : List V} {L L' : List V} (hLL : (L = Y ∧ L' = Z) ∨ (L = Z ∧ L' = Y))
    (hL : L.Nodup) (hd : List.Disjoint Y Z) {v w : V} (hn : Next L v w) :
    par G M Y Z (.orig v) = .orig w := by
  have hex : ∃ w, Next Y v w ∨ Next Z v w := by
    rcases hLL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w, Or.inl hn⟩
    · exact ⟨w, Or.inr hn⟩
  simp only [par, dif_pos hex]
  congr 1
  have hs := hex.choose_spec
  have hvL := (next_mem hn).1
  rcases hLL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hs with hs | hs
    · exact (next_unique hL hn hs).symm
    · exact absurd (next_mem hs).1 (fun h => hd hvL h)
  · rcases hs with hs | hs
    · exact absurd (next_mem hs).1 (fun h => hd h hvL)
    · exact (next_unique hL hn hs).symm

theorem par_nonext {Y Z : List V} {v : V} (h : ¬ ∃ w, Next Y v w ∨ Next Z v w) :
    par G M Y Z (.orig v) = dflt G M (.orig v) := by
  simp only [par, dif_neg h]

theorem par_abt (hM : M.IsMatching) {Y Z : List V} (hY : Y.IsChain (h0Adj G M))
    (hZ : Z.IsChain (h0Adj G M)) : IsABT G M (par G M Y Z) := by
  intro x hxf hx
  cases x with
  | f => exact absurd rfl hxf
  | aux u => exact dflt_mem hx hxf
  | orig v =>
    by_cases hex : ∃ w, Next Y v w ∨ Next Z v w
    · simp only [par, dif_pos hex]
      rcases hex.choose_spec with hs | hs
      · exact (next_chain hY hs).2
      · exact (next_chain hZ hs).2
    · rw [par_nonext hex]; exact dflt_mem hx hxf

theorem reach_list (hM : M.IsMatching) {x : V} {L : List V} (hne : L ≠ []) (hh : L.head? = some x)
    (hc : L.IsChain (h0Adj G M)) (hx : Reach G M (.orig x)) : ∀ v ∈ L, Reach G M (.orig v) := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact reach_chain hM l a hc hx

theorem main (hM : M.IsMatching) (hA : HasAugPath M) (y z : V) (hyz : G.Adj y z)
    (hy : Reach G M (.orig y)) (hz : Reach G M (.orig z))
    (hcl : cl (h0Adj G M) y ≠ cl (h0Adj G M) z) :
    ((2 * ell M + 5 : ℕ) : ℕ∞) ≤ vlevelE G M s(.orig y, .orig z) := by
  have hne : y ≠ z := fun e => hcl (by rw [e])
  obtain ⟨Y, Z, hY, hZ, hd⟩ :=
    (lemma_3_1_paths V (h0Adj G M) (h0_acyc hM) y z hne).mp hcl
  obtain ⟨⟨hYne, hYnd, hYc⟩, hYh, u, hYl, hus⟩ := hY
  obtain ⟨⟨hZne, hZnd, hZc⟩, hZh, u', hZl, hu's⟩ := hZ
  have reachY := reach_list hM hYne hYh hYc hy
  have reachZ := reach_list hM hZne hZh hZc hz
  have huY : u ∈ Y := List.mem_of_getLast? hYl
  have hu'Z : u' ∈ Z := List.mem_of_getLast? hZl
  have hyY : y ∈ Y := List.mem_of_mem_head? hYh
  have hzZ : z ∈ Z := List.mem_of_mem_head? hZh
  have hT : IsABT G M (par G M Y Z) := par_abt hM hYc hZc
  have Tsink : ∀ s, IsSink (h0Adj G M) s → Reach G M (.orig s) →
      par G M Y Z (.orig s) = .aux s ∧ IsNeutral M s := by
    intro s hsk hr
    have hnn : ¬ ∃ w, Next Y s w ∨ Next Z s w := by
      rintro ⟨w, hn | hn⟩
      · exact hsk w (next_chain hYc hn)
      · exact hsk w (next_chain hZc hn)
    rw [par_nonext hnn]
    exact sink_cand hr hsk (dflt_mem hr (by simp))
  have TstayY : ∀ v ∈ Y, (∃ w ∈ Y, par G M Y Z (.orig v) = .orig w) ∨
      par G M Y Z (.orig v) = .aux u := by
    intro v hv
    rcases mem_split_last hv with ⟨w, hn⟩ | hl
    · left; exact ⟨w, (next_mem hn).2, par_next (Or.inl ⟨rfl, rfl⟩) hYnd hd hn⟩
    · right
      rw [hYl] at hl
      have e := Option.some.inj hl
      subst e
      exact (Tsink u hus (reachY u huY)).1
  have TstayZ : ∀ v ∈ Z, (∃ w ∈ Z, par G M Y Z (.orig v) = .orig w) ∨
      par G M Y Z (.orig v) = .aux u' := by
    intro v hv
    rcases mem_split_last hv with ⟨w, hn⟩ | hl
    · left; exact ⟨w, (next_mem hn).2, par_next (Or.inr ⟨rfl, rfl⟩) hZnd hd hn⟩
    · right
      rw [hZl] at hl
      have e := Option.some.inj hl
      subst e
      exact (Tsink u' hu's (reachZ u' hu'Z)).1
  -- y lies in the subtree of u
  have sub : ∀ (t s : List V) (v : V), Y = s ++ v :: t →
      ∃ k, (parT (par G M Y Z))^[k] (.orig v) = .orig u := by
    intro t
    induction t with
    | nil =>
      intro s v hv
      refine ⟨0, ?_⟩
      rw [hv] at hYl
      simp at hYl
      simp [hYl]
    | cons w t ih =>
      intro s v hv
      have hn : Next Y v w := ⟨s, t, hv⟩
      obtain ⟨k, hk⟩ := ih (s ++ [v]) w (by rw [hv]; simp)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have h1 : parT (par G M Y Z) (.orig v) = .orig w := by
        show par G M Y Z (.orig v) = .orig w
        exact par_next (Or.inl ⟨rfl, rfl⟩) hYnd hd hn
      rw [h1]
      exact hk
  have hsubY : InSubtree G M (par G M Y Z) (.orig u) (.orig y) := by
    refine ⟨hy, ?_⟩
    obtain ⟨s, t, h⟩ := List.append_of_mem hyY
    exact sub t s y h
  -- z does not lie in the subtree of u
  have hTu' := Tsink u' hu's (reachZ u' hu'Z)
  have hcand : (.aux u' : ExtV V) ∈ candParents G M (.orig u') := by
    have := hT (.orig u') (by simp) (reachZ u' hu'Z)
    rw [hTu'.1] at this
    exact this
  have hlt1 := (lemma_3_3 G M hM _ (reachZ u' hu'Z)).1 _ hcand
  have hraux : Reach G M (.aux u') := lt_trans hlt1 (reachZ u' hu'Z)
  have Sstep : ∀ x, ((∃ v ∈ Z, x = .orig v) ∨ x = .aux u' ∨ x = .f) →
      ((∃ v ∈ Z, parT (par G M Y Z) x = .orig v) ∨ parT (par G M Y Z) x = .aux u' ∨
        parT (par G M Y Z) x = .f) := by
    rintro x (⟨v, hv, rfl⟩ | rfl | rfl)
    · show (∃ w ∈ Z, par G M Y Z (.orig v) = .orig w) ∨ par G M Y Z (.orig v) = .aux u' ∨
        par G M Y Z (.orig v) = .f
      rcases TstayZ v hv with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · show (∃ w ∈ Z, dflt G M (.aux u') = .orig w) ∨ dflt G M (.aux u') = .aux u' ∨
        dflt G M (.aux u') = .f
      have hc : dflt G M (.aux u') ∈ candParents G M (.aux u') := dflt_mem hraux (by simp)
      have hadj := cand_adj G M hc
      generalize dflt G M (.aux u') = c at hc hadj ⊢
      cases c with
      | f => exact Or.inr (Or.inr rfl)
      | aux w => exact absurd hadj (by simp [extGraph, extAdj])
      | orig b =>
        exfalso
        have h2 : u' = b ∧ IsNeutral M u' := hadj
        obtain ⟨rfl, _⟩ := h2
        have hlt2 := (lemma_3_3 G M hM _ hraux).1 _ hc
        exact lt_irrefl _ (lt_trans hlt1 hlt2)
    · exact Or.inr (Or.inr rfl)
  have Siter : ∀ k, (∃ v ∈ Z, (parT (par G M Y Z))^[k] (.orig z) = .orig v) ∨
      (parT (par G M Y Z))^[k] (.orig z) = .aux u' ∨ (parT (par G M Y Z))^[k] (.orig z) = .f := by
    intro k
    induction k with
    | zero => exact Or.inl ⟨z, hzZ, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Sstep _ (by
        rcases ih with ⟨v, hv, h⟩ | h | h
        · exact Or.inl ⟨v, hv, h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
  have hnsub : ¬ InSubtree G M (par G M Y Z) (.orig u) (.orig z) := by
    rintro ⟨_, k, hk⟩
    rcases Siter k with ⟨v, hv, h⟩ | h | h
    · rw [hk] at h
      cases h
      exact hd huY hv
    · rw [hk] at h; cases h
    · rw [hk] at h; cases h
  -- {y, z} is not a tree edge
  have hnt : ¬ IsTreeEdge G M (par G M Y Z) s(.orig z, .orig y) := by
    rintro ⟨v, _, _, he⟩
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      rcases TstayZ z hzZ with ⟨w, hw, he⟩ | he
      · rw [he] at h2; cases h2; exact hd hyY hw
      · rw [he] at h2; cases h2
    · subst h2
      rcases TstayY y hyY with ⟨w, hw, he⟩ | he
      · rw [he] at h1; cases h1; exact hd hw hzZ
      · rw [he] at h1; cases h1
  have hinc : IsIncoming G M (par G M Y Z) (.orig u) s(.orig y, .orig z) := by
    refine ⟨?_, ?_, .orig z, .orig y, Sym2.eq_swap, hnsub, hsubY⟩
    · exact (SimpleGraph.mem_edgeSet _).mpr hyz
    · rw [Sym2.eq_swap]; exact hnt
  have hru := reachY u huY
  have h38 := lemma_3_8 G M hM (par G M Y Z) hT
  have e1 := h38.1 _ hru
  have h2 := (h38.2 hA u (Tsink u hus hru).2).1
  calc ((2 * ell M + 5 : ℕ) : ℕ∞) ≤ vlevelV G M (.orig u) := h2
    _ = _ := e1
    _ ≤ vlevelE G M s(.orig y, .orig z) := iInf₂_le _ hinc

end ForgetAlt.PD313

open ForgetAlt BergeMatching.Core in
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (hA : HasAugPath M) (y z : V) (hyz : G.Adj y z) (hy : Reach G M (.orig y))
    (hz : Reach G M (.orig z)) (hcl : cl (h0Adj G M) y ≠ cl (h0Adj G M) z) :
    ((2 * ell M + 5 : ℕ) : ℕ∞) ≤ vlevelE G M s(.orig y, .orig z) :=
  ForgetAlt.PD313.main hM hA y z hyz hy hz hcl
