-- Prove2me | solution 1 for AuctionMatroidInt.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:42:17.664653+00:00
-- url     : https://prove2.me/submissions/b7ace650-8269-4217-8de9-ef7553b1ba4c

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_ba.hex_dc.Def_AuctionMatroidInt_QueryTree
import Definitions.hex_38.hex_0b.Def_AuctionMatroidInt_IsMaxBase
import Definitions.hex_29.hex_a8.Def_AuctionMatroidInt_maxBaseWeight
import Definitions.hex_62.hex_98.Def_AuctionMatroidInt_roundUp
import Definitions.hex_55.hex_a7.Def_CombOpt_MatroidPolytope_weight
import Definitions.hex_ae.hex_23.Def_AuctionMatroidInt_Loopless
import Definitions.hex_6b.hex_0e.Def_AuctionMatroidInt_Alg3RoundStart
import Definitions.hex_1f.hex_6b.Def_AuctionMatroidInt_potential
import Definitions.hex_43.hex_7b.Def_CombOpt_MatroidPolytope_IsMaxWeightIndep
import Theorems.hex_c8.hex_51.Thm_AuctionMatroidInt_lemma_2_2
import Theorems.hex_39.hex_86.Thm_AuctionMatroidInt_lemma_5_3

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Basic

open CombOpt.MatroidPolytope

variable {α : Type*} [DecidableEq α]

/-- Any independent subset of `A` extends to a basis of `A`. -/
lemma exists_basis_extend [Fintype α] (I : Finset α → Prop) (A J : Finset α) (hJ : I J)
    (hJA : J ⊆ A) : ∃ B, IsBasisOf I A B ∧ J ⊆ B := by
  classical
  let C : Finset (Finset α) := A.powerset.filter (fun J' => J ⊆ J' ∧ I J')
  have hne : C.Nonempty := ⟨J, by simp [C, hJA, hJ]⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image C Finset.card hne
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hB
  refine ⟨B, ⟨hB.1, hB.2.2, ?_⟩, hB.2.1⟩
  intro J' hBJ' hJ'A hJ'
  have : J' ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hJ'A, hB.2.1.trans hBJ', hJ'⟩
  have := hmax J' this
  exact (Finset.eq_of_subset_of_card_le hBJ' this).symm

end AuctionMatroidInt.Dev.Basic
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Conv

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.Conv
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L51

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.L51

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv
  AuctionMatroidInt.Dev.L51

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Alg3

open CombOpt.MatroidPolytope AuctionMatroidInt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The price/set invariant of Observation 5.2 (a). -/
def Inv (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) : Prop :=
  I₂ X ∧ ∀ e ∈ X, ε * w e ≤ π e ∧ π e < w e

lemma roundUp_pos_iff (ε u : ℝ) (hε : 0 < ε) : 0 < roundUp ε u ↔ 0 < u := by
  unfold roundUp
  split_ifs with h
  · simp only [h, iff_true]; exact zpow_pos (by linarith) _
  · simp [h]

lemma pbar_swap (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) (hI : ¬ I₂ (insert e X)) (f : α) (hf : f ∈ fundCircuitErase I₂ X e)
    (hmin : ∀ g ∈ fundCircuitErase I₂ X e, π f ≤ π g) : pbar I₂ X π e = π f := by
  unfold pbar
  have hne : (fundCircuitErase I₂ X e).Nonempty := ⟨f, hf⟩
  rw [if_neg he, if_neg hI, dif_pos hne]
  exact le_antisymm (Finset.inf'_le _ hf) (Finset.le_inf' _ _ hmin)

lemma pbar_ins (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) (hI : I₂ (insert e X)) : pbar I₂ X π e = 0 := by
  unfold pbar
  rw [if_neg he, if_pos hI]

lemma price_notin (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) : price ε w I₂ X π e = pbar I₂ X π e + ε * w e := by
  unfold price; rw [if_neg he]

open Classical in
/-- All facts about an executed step (Lines 7-14). -/
lemma exec_facts (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₂ : Finset α → Prop)
    (e : α) (s s' : Alg3State α) (hX : Inv ε w I₂ s.X s.π) (he : e ∉ s.X)
    (hex : Alg3Exec ε w I₂ e s s') :
    I₂ s'.X ∧ e ∈ s'.X ∧ s'.π e = price ε w I₂ s.X s.π e ∧ (∀ x, x ≠ e → s'.π x = s.π x) ∧
      s'.X ⊆ insert e s.X ∧ ε * w e ≤ price ε w I₂ s.X s.π e ∧
      weight s'.π s'.X = weight s.π s.X + ε * w e := by
  obtain ⟨hY, hπ, hrest⟩ := hex
  have hπe : s'.π e = price ε w I₂ s.X s.π e := by rw [hπ]; simp
  have hπx : ∀ x, x ≠ e → s'.π x = s.π x := by intro x hx; rw [hπ]; simp [hx]
  by_cases hI : I₂ (insert e s.X)
  · rw [if_pos hI] at hrest
    have hp : price ε w I₂ s.X s.π e = ε * w e := by
      rw [price_notin ε w I₂ _ _ _ he, pbar_ins ε w I₂ _ _ _ he hI]; ring
    refine ⟨hrest ▸ hI, hrest ▸ Finset.mem_insert_self _ _, hπe, hπx, hrest ▸ le_rfl,
      hp ▸ le_rfl, ?_⟩
    rw [hrest]
    unfold weight
    rw [Finset.sum_insert he, hπe, hp]
    rw [Finset.sum_congr rfl (fun x hx => hπx x (fun h => he (h ▸ hx)))]
    ring
  · rw [if_neg hI] at hrest
    obtain ⟨f, hf, hmin, hX'⟩ := hrest
    have hfX : f ∈ s.X := (Finset.mem_filter.mp hf).1
    have hfe : f ≠ e := fun h => he (h ▸ hfX)
    have hp : price ε w I₂ s.X s.π e = s.π f + ε * w e := by
      rw [price_notin ε w I₂ _ _ _ he, pbar_swap ε w I₂ _ _ _ he hI f hf hmin]
    have hfI : I₂ ((insert e s.X).erase f) := (Finset.mem_filter.mp hf).2
    have hpf := (hX.2 f hfX).1
    have hwf := hw f
    refine ⟨hX' ▸ hfI, hX' ▸ Finset.mem_erase.mpr ⟨hfe.symm, Finset.mem_insert_self _ _⟩, hπe, hπx,
      hX' ▸ Finset.erase_subset _ _, ?_, ?_⟩
    · rw [hp]; nlinarith
    · rw [hX', Finset.erase_insert_of_ne hfe.symm]
      unfold weight
      have hne : e ∉ s.X.erase f := fun h => he (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hne, hπe, hp]
      rw [Finset.sum_congr rfl (fun x hx => hπx x (fun h => he (h ▸ Finset.mem_of_mem_erase hx)))]
      rw [Finset.sum_erase_eq_sub hfX]
      ring

open Classical in
lemma step_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (Xs : Finset α) (πs : α → ℝ) (e : α) (s s' : Alg3State α)
    (hX : Inv ε w I₂ s.X s.π) (he : e ∉ s.X) (hstep : Alg3Step ε w I₁ I₂ Xs πs e s s') :
    Inv ε w I₂ s'.X s'.π ∧ s'.X ⊆ insert e s.X := by
  rcases hstep with ⟨hc, hex⟩ | ⟨_, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exec_facts ε hε w hw I₂ e s s' hX he hex
    have hq : 0 < roundUp ε (w e - price ε w I₂ s.X s.π e) := by
      have := hc.2.1
      rw [← hc.1] at this
      exact this
    have hlt := (roundUp_pos_iff ε _ hε).mp hq
    refine ⟨⟨h1, fun x hx => ?_⟩, h5⟩
    by_cases hxe : x = e
    · subst hxe
      rw [h3]; exact ⟨h6, by linarith⟩
    · have := h5 hx
      have hxs : x ∈ s.X := by
        rcases Finset.mem_insert.mp this with h | h
        · exact absurd h hxe
        · exact h
      rw [h4 x hxe]; exact hX.2 x hxs
  · exact ⟨hX, Finset.subset_insert _ _⟩

lemma scan_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (Xs : Finset α) (πs : α → ℝ) (l : List α) (s s'' : Alg3State α)
    (hscan : Alg3Scan ε w I₁ I₂ Xs πs l s s'') :
    l.Nodup → (∀ e ∈ l, e ∉ s.X) → Inv ε w I₂ s.X s.π →
      Inv ε w I₂ s''.X s''.π ∧ s''.X ⊆ s.X ∪ l.toFinset := by
  induction hscan with
  | nil s => intro _ _ h; exact ⟨h, Finset.subset_union_left⟩
  | cons e l s s' s'' hstep hrest ih =>
    intro hnd hnot hinv
    have hnd' := List.nodup_cons.mp hnd
    have he : e ∉ s.X := hnot e (List.mem_cons_self)
    obtain ⟨hinv', hsub⟩ := step_inv ε hε w hw I₁ I₂ Xs πs e s s' hinv he hstep
    have hnot' : ∀ x ∈ l, x ∉ s'.X := by
      intro x hx hxX
      rcases Finset.mem_insert.mp (hsub hxX) with h | h
      · exact hnd'.1 (h ▸ hx)
      · exact hnot x (List.mem_cons_of_mem _ hx) h
    obtain ⟨h1, h2⟩ := ih hnd'.2 hnot' hinv'
    refine ⟨h1, fun x hx => ?_⟩
    rcases Finset.mem_union.mp (h2 hx) with h | h
    · rcases Finset.mem_insert.mp (hsub h) with rfl | h'
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ (by simp at h ⊢; exact Or.inr h)

lemma roundStart_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₂ : IsMatroid I₂) (X : Finset α) (π : α → ℝ)
    (h : Alg3RoundStart ε w I₁ I₂ X π) : Inv ε w I₂ X π := by
  induction h with
  | init π₀ => exact ⟨hI₂.1.1, by simp⟩
  | next X π s' _ hround ih =>
    obtain ⟨l, hnd, hmem, hscan⟩ := hround
    exact (scan_inv ε hε w hw I₁ I₂ X π l _ _ hscan hnd
      (fun e he => (hmem e).mp he) ih).1

lemma partial_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₂ : IsMatroid I₂) (Xs : Finset α) (πs : α → ℝ)
    (hstart : Alg3RoundStart ε w I₁ I₂ Xs πs) (l : List α) (s : Alg3State α)
    (hs : Alg3Partial ε w I₁ I₂ Xs πs l s) :
    Inv ε w I₂ s.X s.π ∧ s.X ⊆ Xs ∪ l.toFinset := by
  obtain ⟨hnd, hnot, hscan⟩ := hs
  exact scan_inv ε hε w hw I₁ I₂ Xs πs l _ _ hscan hnd hnot
    (roundStart_inv ε hε w hw I₁ I₂ hI₂ Xs πs hstart)

end AuctionMatroidInt.Dev.Alg3

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L55

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.L51

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.L55

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.L55
  AuctionMatroidInt.Dev.L51

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Span

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.L55

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.Span

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.Span

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L54

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.Span
  AuctionMatroidInt.Dev.L51

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma scan_append (ε : ℝ) (w : α → ℝ) (I₁ I₂ : Finset α → Prop) (Xs : Finset α) (πs : α → ℝ)
    (l1 l2 : List α) (a b c : Alg3State α) (h1 : Alg3Scan ε w I₁ I₂ Xs πs l1 a b)
    (h2 : Alg3Scan ε w I₁ I₂ Xs πs l2 b c) : Alg3Scan ε w I₁ I₂ Xs πs (l1 ++ l2) a c := by
  induction h1 with
  | nil s => simpa using h2
  | cons e l s s' s'' hstep hrest ih =>
    exact Alg3Scan.cons e _ s s' c hstep (ih h2)

lemma exists_maxBase (I : Finset α → Prop) (hI : IsMatroid I) (c : α → ℝ) :
    ∃ B, IsMaxBase I c B ∧ (∅ : Finset α) ⊆ B := by
  classical
  let bases : Finset (Finset α) := Finset.univ.filter (IsBasisOf I Finset.univ)
  have hbne : bases.Nonempty := by
    obtain ⟨B0, hB0, _⟩ := exists_basis_extend I Finset.univ ∅ hI.1.1 (Finset.empty_subset _)
    exact ⟨B0, by simp [bases, hB0]⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image bases (weight c) hbne
  have hB' : IsBasisOf I Finset.univ B := by simpa [bases] using hB
  exact ⟨B, ⟨hB', fun B' hB'' => hmax B' (by simpa [bases] using hB'')⟩, Finset.empty_subset _⟩

lemma weight_neg (q : α → ℝ) (B : Finset α) : weight (fun e => - q e) B = - weight q B := by
  unfold weight; rw [Finset.sum_neg_distrib]

lemma isMin_neg (I : Finset α → Prop) (q : α → ℝ) (B : Finset α) (h : IsMaxBase I q B) :
    IsMinBase I (fun e => - q e) B := by
  refine ⟨h.1, fun B' hB' => ?_⟩
  rw [weight_neg, weight_neg]
  linarith [h.2 B' hB']

lemma isMax_neg (I : Finset α → Prop) (q : α → ℝ) (B : Finset α)
    (h : IsMinBase I (fun e => - q e) B) : IsMaxBase I q B := by
  refine ⟨h.1, fun B' hB' => ?_⟩
  have := h.2 B' hB'
  rw [weight_neg, weight_neg] at this
  linarith

/-- The invariants (1), (2) of the proof of Lemma 5.4. -/
def Q (ε : ℝ) (w : α → ℝ) (I₁ I₂ : Finset α → Prop) (Xs : Finset α) (πs : α → ℝ)
    (s : Alg3State α) : Prop :=
  Xs ⊆ s.Y ∧ s.X ⊆ s.Y ∧ (∃ B, IsMaxBase I₁ (utility ε w I₂ Xs πs) B ∧ s.Y ⊆ B) ∧
    ∀ e' ∈ s.X, utility ε w I₂ s.X s.π e' = utility ε w I₂ Xs πs e'

open Classical in
lemma step_Q (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (Xs : Finset α) (πs : α → ℝ) (e : α) (s s' : Alg3State α)
    (hX : Inv ε w I₂ s.X s.π) (he : e ∉ s.X) (hstep : Alg3Step ε w I₁ I₂ Xs πs e s s')
    (hQ : Q ε w I₁ I₂ Xs πs s) : Q ε w I₁ I₂ Xs πs s' := by
  rcases hstep with ⟨hc, hex⟩ | ⟨_, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exec_facts ε hε w hw I₂ e s s' hX he hex
    obtain ⟨hQ1, hQ2, hQ3, hQ4⟩ := hQ
    have hY : s'.Y = insert e s.Y := hex.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hY]; exact hQ1.trans (Finset.subset_insert _ _)
    · rw [hY]
      intro x hx
      rcases Finset.mem_insert.mp (h5 hx) with rfl | h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hQ2 h)
    · obtain ⟨B, hB, hsub⟩ := hc.2.2
      exact ⟨B, hB, hY ▸ hsub⟩
    · intro e' he'
      by_cases hee : e' = e
      · subst hee
        unfold utility
        have : price ε w I₂ s'.X s'.π e' = price ε w I₂ s.X s.π e' := by
          unfold price at h3 ⊢
          rw [if_pos h2, h3]
        rw [this]
        exact hc.1
      · have hxs : e' ∈ s.X := by
          rcases Finset.mem_insert.mp (h5 he') with h | h
          · exact absurd h hee
          · exact h
        have : price ε w I₂ s'.X s'.π e' = price ε w I₂ s.X s.π e' := by
          unfold price
          rw [if_pos he', if_pos hxs, h4 e' hee]
        rw [← hQ4 e' hxs]
        unfold utility
        rw [this]
  · exact hQ

lemma scan_Q (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (hI₁ : IsMatroid I₁) (hI₂ : IsMatroid I₂) (hL₁ : Loopless I₁) (hL₂ : Loopless I₂)
    (Xs : Finset α) (πs : α → ℝ) (hstart : Alg3RoundStart ε w I₁ I₂ Xs πs)
    (l : List α) (s s'' : Alg3State α)
    (hscan : Alg3Scan ε w I₁ I₂ Xs πs l s s'') :
    ∀ pre : List α, Alg3Partial ε w I₁ I₂ Xs πs pre s → (pre ++ l).Nodup →
      (∀ e ∈ l, e ∉ Xs) → Q ε w I₁ I₂ Xs πs s →
      Q ε w I₁ I₂ Xs πs s'' ∧
        ∀ e', utility ε w I₂ s''.X s''.π e' ≤ utility ε w I₂ s.X s.π e' := by
  induction hscan with
  | nil s => intro pre _ _ _ hQ; exact ⟨hQ, fun e' => le_rfl⟩
  | cons e l s s' s'' hstep hrest ih =>
    intro pre hpart hnd hnot hQ
    obtain ⟨hinv, hsub⟩ := partial_inv ε hε w hw I₁ I₂ hI₂ Xs πs hstart pre s hpart
    have hnd' : (pre ++ e :: l).Nodup := hnd
    have hel : e ∉ pre := by
      intro h
      have := List.nodup_append.mp hnd'
      exact this.2.2 e h e (List.mem_cons_self) rfl
    have heXs : e ∉ Xs := hnot e (List.mem_cons_self)
    have heX : e ∉ s.X := by
      intro h
      rcases Finset.mem_union.mp (hsub h) with h' | h'
      · exact heXs h'
      · exact hel (List.mem_toFinset.mp h')
    have hQ' := step_Q ε hε w hw I₁ I₂ Xs πs e s s' hinv heX hstep hQ
    have hmono := fun e' => AuctionMatroidInt.lemma_5_3 ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ Xs πs
      hstart pre s hpart e heXs hel s' hstep e'
    have hpart' : Alg3Partial ε w I₁ I₂ Xs πs (pre ++ [e]) s' := by
      obtain ⟨hn, hm, hsc⟩ := hpart
      refine ⟨?_, ?_, ?_⟩
      · have := List.nodup_append.mp (show ((pre ++ [e]) ++ l).Nodup by simpa using hnd')
        exact this.1
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hm x h
        · rw [List.mem_singleton] at h; exact h ▸ heXs
      · exact scan_append ε w I₁ I₂ Xs πs pre [e] _ s s' hsc (Alg3Scan.cons e [] s s' s' hstep (Alg3Scan.nil s'))
    have := ih (pre ++ [e]) hpart' (by simpa using hnd') (fun x hx => hnot x (List.mem_cons_of_mem _ hx)) hQ'
    exact ⟨this.1, fun e' => (this.2 e').trans (hmono e').2.2⟩

lemma round_Q (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₁ : IsMatroid I₁) (hI₂ : IsMatroid I₂) (hL₁ : Loopless I₁)
    (hL₂ : Loopless I₂) (Xs : Finset α) (πs : α → ℝ) (hstart : Alg3RoundStart ε w I₁ I₂ Xs πs)
    (hB : ∃ B, IsMaxBase I₁ (utility ε w I₂ Xs πs) B ∧ Xs ⊆ B) (s' : Alg3State α)
    (hround : Alg3Round ε w I₁ I₂ Xs πs s') :
    Q ε w I₁ I₂ Xs πs s' ∧ ∀ e', utility ε w I₂ s'.X s'.π e' ≤ utility ε w I₂ Xs πs e' := by
  obtain ⟨l, hnd, hmem, hscan⟩ := hround
  obtain ⟨B, hB1, hB2⟩ := hB
  have hQ0 : Q ε w I₁ I₂ Xs πs ⟨Xs, Xs, πs⟩ := ⟨Finset.Subset.refl _, Finset.Subset.refl _, ⟨B, hB1, hB2⟩,
    fun _ _ => rfl⟩
  have hpart0 : Alg3Partial ε w I₁ I₂ Xs πs [] ⟨Xs, Xs, πs⟩ :=
    ⟨List.nodup_nil, by simp, Alg3Scan.nil _⟩
  exact scan_Q ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ Xs πs hstart l _ _ hscan [] hpart0
    (by simpa using hnd) (fun e he => (hmem e).mp he) hQ0

lemma round_maxbase (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₁ : IsMatroid I₁) (hI₂ : IsMatroid I₂) (hL₁ : Loopless I₁)
    (hL₂ : Loopless I₂) (Xs : Finset α) (πs : α → ℝ) (hstart : Alg3RoundStart ε w I₁ I₂ Xs πs)
    (hB : ∃ B, IsMaxBase I₁ (utility ε w I₂ Xs πs) B ∧ Xs ⊆ B) (s' : Alg3State α)
    (hround : Alg3Round ε w I₁ I₂ Xs πs s') :
    ∃ B, IsMaxBase I₁ (utility ε w I₂ s'.X s'.π) B ∧ s'.X ⊆ B := by
  obtain ⟨⟨_, hQ2, ⟨B, hB1, hB2⟩, hQ4⟩, hmono⟩ :=
    round_Q ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ Xs πs hstart hB s' hround
  obtain ⟨B', hB'1, hB'2⟩ := AuctionMatroidInt.lemma_2_2 I₁ hI₁ s'.X
    (fun e => - utility ε w I₂ Xs πs e) (fun e => - utility ε w I₂ s'.X s'.π e)
    (fun e => by simpa using hmono e) (fun e he => by simpa using (hQ4 e he).symm)
    ⟨B, isMin_neg I₁ _ B hB1, hQ2.trans hB2⟩
  exact ⟨B', isMax_neg I₁ _ B' hB'1, hB'2⟩

lemma start_maxbase (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₁ : IsMatroid I₁) (hI₂ : IsMatroid I₂) (hL₁ : Loopless I₁)
    (hL₂ : Loopless I₂) (X : Finset α) (π : α → ℝ) (h : Alg3RoundStart ε w I₁ I₂ X π) :
    ∃ B, IsMaxBase I₁ (utility ε w I₂ X π) B ∧ X ⊆ B := by
  induction h with
  | init π₀ => exact exists_maxBase I₁ hI₁ _
  | next X π s' hst hround ih =>
    exact round_maxbase ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ X π hst ih s' hround

end AuctionMatroidInt.Dev.L54

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.L54

theorem chk_lemma_5_4 {α : Type*} [Fintype α] [DecidableEq α] (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (hI₁ : CombOpt.MatroidPolytope.IsMatroid I₁) (hI₂ : CombOpt.MatroidPolytope.IsMatroid I₂)
    (hL₁ : Loopless I₁) (hL₂ : Loopless I₂) :
    (∀ (X : Finset α) (π : α → ℝ), Alg3RoundStart ε w I₁ I₂ X π →
      ∃ B, IsMaxBase I₁ (utility ε w I₂ X π) B ∧ X ⊆ B) ∧
    (∀ (Xs : Finset α) (πs : α → ℝ) (l : List α) (s : Alg3State α),
      Alg3RoundStart ε w I₁ I₂ Xs πs → Alg3Partial ε w I₁ I₂ Xs πs l s →
      ∃ B, IsMaxBase I₁ (utility ε w I₂ Xs πs) B ∧ s.Y ⊆ B) ∧
    (∀ (Xs : Finset α) (πs : α → ℝ) (l : List α) (s : Alg3State α),
      Alg3RoundStart ε w I₁ I₂ Xs πs → Alg3Partial ε w I₁ I₂ Xs πs l s →
      I₁ s.X ∧ I₂ s.X) := by
  have hQ : ∀ (Xs : Finset α) (πs : α → ℝ) (l : List α) (s : Alg3State α),
      Alg3RoundStart ε w I₁ I₂ Xs πs → Alg3Partial ε w I₁ I₂ Xs πs l s →
      Q ε w I₁ I₂ Xs πs s := by
    intro Xs πs l s hst hpart
    obtain ⟨B, hB1, hB2⟩ := start_maxbase ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ Xs πs hst
    have hQ0 : Q ε w I₁ I₂ Xs πs ⟨Xs, Xs, πs⟩ := ⟨Finset.Subset.refl _, Finset.Subset.refl _,
      ⟨B, hB1, hB2⟩, fun _ _ => rfl⟩
    have hpart0 : Alg3Partial ε w I₁ I₂ Xs πs [] ⟨Xs, Xs, πs⟩ :=
      ⟨List.nodup_nil, by simp, Alg3Scan.nil _⟩
    obtain ⟨hnd, hnot, hscan⟩ := hpart
    exact (scan_Q ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ Xs πs hst l _ _ hscan [] hpart0
      (by simpa using hnd) hnot hQ0).1
  refine ⟨fun X π h => start_maxbase ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ X π h, ?_, ?_⟩
  · intro Xs πs l s hst hpart
    obtain ⟨_, _, ⟨B, hB1, hB2⟩, _⟩ := hQ Xs πs l s hst hpart
    exact ⟨B, hB1, hB2⟩
  · intro Xs πs l s hst hpart
    obtain ⟨_, hQ2, ⟨B, hB1, hB2⟩, _⟩ := hQ Xs πs l s hst hpart
    refine ⟨?_, (partial_inv ε hε w hw I₁ I₂ hI₂ Xs πs hst l s hpart).1.1⟩
    exact hI₁.1.2 _ _ (hQ2.trans hB2) hB1.1.2.1

end AuctionMatroidInt
end

theorem solution : type_of% @AuctionMatroidInt.chk_lemma_5_4 := @AuctionMatroidInt.chk_lemma_5_4
