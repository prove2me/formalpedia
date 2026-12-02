-- Prove2me | solution 1 for AuctionMatroidInt.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:33:08.238607+00:00
-- url     : https://prove2.me/submissions/6e46dfa5-ebff-466a-a762-ba0bfafb6b7e

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_ba.hex_dc.Def_AuctionMatroidInt_QueryTree
import Definitions.hex_38.hex_0b.Def_AuctionMatroidInt_IsMaxBase
import Definitions.hex_29.hex_a8.Def_AuctionMatroidInt_maxBaseWeight
import Definitions.hex_62.hex_98.Def_AuctionMatroidInt_roundUp
import Theorems.hex_52.hex_0c.Thm_CombOpt_MatroidPolytope_isMaxWeightIndep_iff
import Definitions.hex_55.hex_a7.Def_CombOpt_MatroidPolytope_weight
import Definitions.hex_ae.hex_23.Def_AuctionMatroidInt_Loopless
import Definitions.hex_6b.hex_0e.Def_AuctionMatroidInt_Alg3RoundStart
import Definitions.hex_1f.hex_6b.Def_AuctionMatroidInt_potential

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

lemma le_maxBaseWeight (I : Finset α → Prop) (q : α → ℝ) (B : Finset α)
    (hB : IsBasisOf I Finset.univ B) : weight q B ≤ maxBaseWeight I q := by
  unfold maxBaseWeight
  rw [dif_pos ⟨B, by simpa using hB⟩]
  exact Finset.le_sup' (f := weight q) (by simpa using hB)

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

lemma roundUp_ge (ε u : ℝ) (hε : 0 < ε) : u ≤ roundUp ε u := by
  unfold roundUp
  split_ifs with h
  · have h1 : (1 : ℝ) < 1 + ε := by linarith
    have : u = (1 + ε) ^ (Real.logb (1 + ε) u) := (Real.rpow_logb (by linarith) h1.ne' h).symm
    calc u = (1 + ε) ^ (Real.logb (1 + ε) u) := this
      _ ≤ (1 + ε) ^ ((⌈Real.logb (1 + ε) u⌉ : ℤ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1.le (Int.le_ceil _)
      _ = (1 + ε) ^ (⌈Real.logb (1 + ε) u⌉ : ℤ) := Real.rpow_intCast _ _
  · push_neg at h; exact h

lemma roundUp_nonneg (ε u : ℝ) (hε : 0 < ε) : 0 ≤ roundUp ε u := by
  unfold roundUp
  split_ifs
  · exact (zpow_pos (by linarith) _).le
  · exact le_rfl

lemma utility_nonneg (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α)
    (π : α → ℝ) (e : α) : 0 ≤ utility ε w I₂ X π e := roundUp_nonneg ε _ hε

lemma weight_le_maxBase (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (I₁ I₂ : Finset α → Prop)
    (X : Finset α) (π : α → ℝ) (Y : Finset α) (hY : I₁ Y) :
    weight (utility ε w I₂ X π) Y ≤ maxBaseWeight I₁ (utility ε w I₂ X π) := by
  obtain ⟨B, hB, hYB⟩ := exists_basis_extend I₁ Finset.univ Y hY (Finset.subset_univ _)
  refine le_trans ?_ (le_maxBaseWeight I₁ _ B hB)
  exact Finset.sum_le_sum_of_subset_of_nonneg hYB (fun x _ _ => utility_nonneg ε hε w I₂ X π x)

open Classical in
lemma pbar_nonneg_aux (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (hinv : Inv ε w I₂ X π) (e : α) :
    0 ≤ pbar I₂ X π e := by
  unfold pbar
  have hπ : ∀ x ∈ X, 0 ≤ π x := fun x hx => by
    have := (hinv.2 x hx).1
    have := hw x
    nlinarith
  split_ifs with h1 h2 h3
  · exact hπ e h1
  · exact le_rfl
  · obtain ⟨f, hf, hfmin⟩ := Finset.exists_mem_eq_inf' h3 π
    rw [hfmin]
    exact hπ f ((Finset.mem_filter.mp hf).1)
  · exact le_rfl

open Classical in
/-- X is a pbar-maximum independent set of M₂. -/
lemma X_isMax (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₂ : Finset α → Prop)
    (hI₂ : IsMatroid I₂) (X : Finset α) (π : α → ℝ) (hinv : Inv ε w I₂ X π) :
    IsMaxWeightIndep I₂ (pbar I₂ X π) X := by
  rw [CombOpt.MatroidPolytope.isMaxWeightIndep_iff I₂ hI₂ _ X hinv.1]
  have hpb : ∀ x ∈ X, pbar I₂ X π x = π x := fun x hx => by unfold pbar; rw [if_pos hx]
  have hπ : ∀ x ∈ X, 0 ≤ π x := fun x hx => by
    have := (hinv.2 x hx).1
    have := hw x
    nlinarith
  refine ⟨fun e he => by rw [hpb e he]; exact hπ e he, ?_, ?_⟩
  · intro e he hI
    unfold pbar; rw [if_neg he, if_pos hI]
  · intro e f he hf hswap
    rw [hpb f hf]
    unfold pbar
    rw [if_neg he]
    split_ifs with h1 h3
    · exact hπ f hf
    · have hfm : f ∈ fundCircuitErase I₂ X e := by
        unfold fundCircuitErase
        exact Finset.mem_filter.mpr ⟨hf, hswap⟩
      exact Finset.inf'_le _ hfm
    · exact hπ f hf

end AuctionMatroidInt.Dev.L55

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.L55
  AuctionMatroidInt.Dev.L51

theorem chk_lemma_5_5 {α : Type*} [Fintype α] [DecidableEq α] (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (hI₁ : CombOpt.MatroidPolytope.IsMatroid I₁) (hI₂ : CombOpt.MatroidPolytope.IsMatroid I₂)
    (hL₁ : Loopless I₁) (hL₂ : Loopless I₂)
    (Xs : Finset α) (πs : α → ℝ) (hstart : Alg3RoundStart ε w I₁ I₂ Xs πs)
    (l : List α) (s : Alg3State α) (hs : Alg3Partial ε w I₁ I₂ Xs πs l s)
    (Y : Finset α) (hY₁ : I₁ Y) (hY₂ : I₂ Y) :
    (1 - ε) * CombOpt.MatroidPolytope.weight w Y ≤ potential ε w I₁ I₂ s.X s.π := by
  obtain ⟨hinv, _⟩ := partial_inv ε hε w hw I₁ I₂ hI₂ Xs πs hstart l s hs
  have hmax := X_isMax ε hε w hw I₂ hI₂ s.X s.π hinv
  have h1 : weight (pbar I₂ s.X s.π) Y ≤ weight s.π s.X := by
    have := hmax.2 Y hY₂
    have hX : weight (pbar I₂ s.X s.π) s.X = weight s.π s.X := by
      unfold weight
      exact Finset.sum_congr rfl (fun x hx => by unfold pbar; rw [if_pos hx])
    linarith
  have h2 := weight_le_maxBase ε hε w I₁ I₂ s.X s.π Y hY₁
  have h3 : ∀ e, (1 - ε) * w e ≤ pbar I₂ s.X s.π e + utility ε w I₂ s.X s.π e := by
    intro e
    have hq : w e - price ε w I₂ s.X s.π e ≤ utility ε w I₂ s.X s.π e := roundUp_ge ε _ hε
    have hp : price ε w I₂ s.X s.π e ≤ pbar I₂ s.X s.π e + ε * w e := by
      unfold price
      split_ifs with h
      · have := hw e
        have := pbar_nonneg_aux ε hε w hw I₂ s.X s.π hinv e
        have hpe : pbar I₂ s.X s.π e = s.π e := by unfold pbar; rw [if_pos h]
        rw [hpe]; nlinarith
      · exact le_rfl
    linarith
  have h4 : (1 - ε) * weight w Y ≤ weight (pbar I₂ s.X s.π) Y + weight (utility ε w I₂ s.X s.π) Y := by
    unfold weight
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun x _ => h3 x)
  unfold potential
  linarith

end AuctionMatroidInt
end

theorem solution : type_of% @AuctionMatroidInt.chk_lemma_5_5 := @AuctionMatroidInt.chk_lemma_5_5
