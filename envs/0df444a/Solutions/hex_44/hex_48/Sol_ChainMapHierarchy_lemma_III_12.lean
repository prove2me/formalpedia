-- Prove2me | solution 1 for ChainMapHierarchy.lemma_III_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:08:25.663485+00:00
-- url     : https://prove2.me/submissions/d899b4d5-16a5-4270-9595-2b95ac5193eb

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open ChainMapHierarchy.BasedComplex

namespace P2M_44483dcf

/-- The boundary matrix of `[C^•, D_•]` in the elementary-map basis:
`∂ E_{(x,y)} = Σ_{y'} ∂_D(y',y) E_{(x,y')} + Σ_{x'} ∂_C(x',x) E_{(x',y)}`. -/
lemma bd_apply (C D : F2Complex) (q p : (chainMapComplex C D).ι) :
    (chainMapComplex C D).bd q p =
      (if q.1 = p.1 then D.bd q.2 p.2 else 0) + (if q.2 = p.2 then C.bd q.1 p.1 else 0) := by
  show homBd C.dual D (elemMap C.dual D p) q.2 q.1 = _
  simp only [homBd, elemMap, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  · simp only [mul_ite, mul_one, mul_zero]
    by_cases h : q.1 = p.1
    · simp [h]
    · simp [h]
  · simp only [ite_mul, one_mul, zero_mul]
    by_cases h : q.2 = p.2
    · simp only [h, and_true, if_true]
      rw [Finset.sum_eq_single p.1]
      · simp only [if_true]
        rfl
      · intro b _ hb
        simp [hb]
      · intro hp
        exact absurd (Finset.mem_univ _) hp
    · simp [h]

lemma bd_ne_zero (C D : F2Complex) (q p : (chainMapComplex C D).ι)
    (h : (chainMapComplex C D).bd q p ≠ 0) :
    (q.1 = p.1 ∧ D.bd q.2 p.2 ≠ 0) ∨ (q.2 = p.2 ∧ C.bd q.1 p.1 ≠ 0) := by
  rw [bd_apply] at h
  by_contra hcon
  have e1 : (if q.1 = p.1 then D.bd q.2 p.2 else 0) = 0 := by
    split_ifs with h4
    · by_contra h5; exact hcon (Or.inl ⟨h4, h5⟩)
    · rfl
  have e2 : (if q.2 = p.2 then C.bd q.1 p.1 else 0) = 0 := by
    split_ifs with h4
    · by_contra h5; exact hcon (Or.inr ⟨h4, h5⟩)
    · rfl
  rw [e1, e2, add_zero] at h
  exact h rfl

lemma deg_apply (C D : F2Complex) (p : (chainMapComplex C D).ι) :
    (chainMapComplex C D).deg p = D.deg p.2 + C.deg p.1 := by
  show D.deg p.2 - -C.deg p.1 = _
  ring

/-- The boundary of `[C^•, D_•]` lowers the degree by one. -/
lemma deg_of_bd (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (q p : (chainMapComplex C D).ι) (h : (chainMapComplex C D).bd q p ≠ 0) :
    (chainMapComplex C D).deg q + 1 = (chainMapComplex C D).deg p := by
  rw [deg_apply, deg_apply]
  rcases bd_ne_zero C D q p h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hD.1 _ _ h2
    rw [h1]; omega
  · have := hC.1 _ _ h2
    rw [h1]; omega

/-- Every column of the boundary matrix of `[C^•, D_•]` has at most `2w` nonzero entries. -/
lemma card_col (C D : F2Complex) (w : ℕ) (hCw : C.IsSparse w) (hDw : D.IsSparse w)
    (p : (chainMapComplex C D).ι) :
    (Finset.univ.filter fun q => (chainMapComplex C D).bd q p ≠ 0).card ≤ 2 * w := by
  let p1 : C.ι := p.1
  let p2 : D.ι := p.2
  let A : Finset (C.ι × D.ι) :=
    (Finset.univ.filter fun y : D.ι => D.bd y p2 ≠ 0).image (fun y => (p1, y))
  let B : Finset (C.ι × D.ι) :=
    (Finset.univ.filter fun x : C.ι => C.bd x p1 ≠ 0).image (fun x => (x, p2))
  have hsub : (Finset.univ.filter fun q => (chainMapComplex C D).bd q p ≠ 0) ⊆ A ∪ B := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    rcases bd_ne_zero C D q p hq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩
      show ((p.1 : C.ι), q.2) = q
      rw [← h1]
      rfl
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩
      show (q.1, (p.2 : D.ι)) = q
      rw [← h1]
      rfl
  have hA : A.card ≤ w := by
    have h2 := hDw.2 p2
    calc A.card ≤ (Finset.univ.filter fun y : D.ι => D.bd y p2 ≠ 0).card := Finset.card_image_le
      _ ≤ w := by convert h2
  have hB : B.card ≤ w := by
    have h2 := hCw.2 p1
    calc B.card ≤ (Finset.univ.filter fun x : C.ι => C.bd x p1 ≠ 0).card := Finset.card_image_le
      _ ≤ w := by convert h2
  calc _ ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ ≤ w + w := add_le_add hA hB
    _ = 2 * w := by ring

end P2M_44483dcf

open P2M_44483dcf in
theorem solution (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex) (w : ℕ)
    (hCw : C.IsSparse w) (hDw : D.IsSparse w) :
    ∃ B : Set ((chainMapComplex C D).ι → ZMod 2),
      LinearIndependent (ZMod 2) (fun θ : B => (θ : (chainMapComplex C D).ι → ZMod 2)) ∧
      Submodule.span (ZMod 2) B = (chainMapComplex C D).boundaries 0 ∧
      ∀ θ ∈ B, (Finset.univ.filter fun p => θ p ≠ 0).card ≤ 2 * w := by
  let col : (chainMapComplex C D).ι → (chainMapComplex C D).ι → ZMod 2 :=
    fun p q => (chainMapComplex C D).bd q p
  let S : Set ((chainMapComplex C D).ι → ZMod 2) :=
    col '' {p | (chainMapComplex C D).deg p = 1}
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent (ZMod 2) S
  refine ⟨b, hli, ?_, ?_⟩
  · rw [hspan]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, hp, rfl⟩
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · intro q hq
        by_contra hne
        have := deg_of_bd C D hC hD q p hne
        have hp' : (chainMapComplex C D).deg p = 1 := hp
        omega
      · refine LinearMap.mem_range.mpr ⟨Pi.single p 1, ?_⟩
        funext q
        simp [bdMap, col, Matrix.mulVec, dotProduct, Pi.single_apply]
    · intro v hv
      obtain ⟨hv0, hv1⟩ := Submodule.mem_inf.mp hv
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv1
      have key : (chainMapComplex C D).bdMap u =
          ∑ p ∈ Finset.univ.filter (fun p => (chainMapComplex C D).deg p = 1), u p • col p := by
        funext q
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, col]
        by_cases hq : (chainMapComplex C D).deg q = 0
        · show ∑ p, (chainMapComplex C D).bd q p * u p = _
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : (chainMapComplex C D).deg p = 1
          · simp [hp, mul_comm]
          · have : (chainMapComplex C D).bd q p = 0 := by
              by_contra hne
              have := deg_of_bd C D hC hD q p hne
              omega
            simp [hp, this]
        · rw [hv0 q hq]
          symm
          apply Finset.sum_eq_zero
          intro p hp
          have hp' : (chainMapComplex C D).deg p = 1 := (Finset.mem_filter.mp hp).2
          have : (chainMapComplex C D).bd q p = 0 := by
            by_contra hne
            have := deg_of_bd C D hC hD q p hne
            omega
          simp [this]
      rw [key]
      apply Submodule.sum_mem
      intro p hp
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨p, (Finset.mem_filter.mp hp).2, rfl⟩
  · intro θ hθ
    obtain ⟨p, _, rfl⟩ := hbS hθ
    exact card_col C D w hCw hDw p
