-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.max_le_erase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:29:09.072229+00:00
-- url     : https://prove2.me/submissions/c5eb48df-557c-4b13-94ab-26939f77f8ad

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
import Theorems.hex_ab.hex_d7.Thm_GlobalTheory_algHom_mem_pow_of_le_order
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
namespace UpperTheory.V.UnitaryThreeInertia
section CO
variable {O R : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]
private theorem eq_zero_or_exists_eq_single_of_degree_lt_two {τ : Type} (d : τ →₀ ℕ) (h : Finsupp.degree d < 2) :
    d = 0 ∨ ∃ j, d = Finsupp.single j 1 := by
  by_cases h0 : d = 0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h0 (Finsupp.ext hc)
  have hle : Finsupp.single j 1 ≤ d := by
    rw [Finsupp.single_le_iff]
    omega
  obtain ⟨e, rfl⟩ := exists_add_of_le hle
  have he : Finsupp.degree e = 0 := by
    rw [map_add, Finsupp.degree_single] at h
    omega
  rw [Finsupp.degree_eq_zero_iff] at he
  exact ⟨j, by simp [he]⟩
private theorem two_le_order_sub_constant_add_linear {A τ : Type} [CommRing A] [Fintype τ] (f : MvPowerSeries τ A) :
    ((2 : ℕ) : ℕ∞) ≤ (f - (C (constantCoeff f) + ∑ k, C (coeff (Finsupp.single k 1) f) * X k)).order := by
  classical
  apply MvPowerSeries.nat_le_order
  intro d hd
  rcases eq_zero_or_exists_eq_single_of_degree_lt_two d hd with rfl | ⟨j, rfl⟩
  · simp [coeff_C, coeff_C_mul, coeff_X]
  · simp [coeff_C, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]
end CO
section Wt
variable {O : Type} [CommRing O] {σ : Type} [Finite σ] (w : σ → ℤ)
end Wt
end UpperTheory.V.UnitaryThreeInertia
end
end

set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
variable {O R : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution {σ : Type} [Fintype σ] (π : MvPowerSeries σ O →ₐ[O] R) (hz : ∀ i, π (X i) ∈ maximalIdeal R)
    {f : MvPowerSeries σ O} (hf : π f = 0) {i : σ} (hi : IsUnit (coeff (Finsupp.single i 1) f)) :
    π (X i) ∈ Ideal.span ((fun k => π (X k)) '' {k | k ≠ i}) ⊔ (maximalIdeal O).map (algebraMap O R) ⊔
      maximalIdeal R ^ 2 := by
  classical
  set I := Ideal.span ((fun k => π (X k)) '' {k | k ≠ i}) ⊔ (maximalIdeal O).map (algebraMap O R) ⊔
    maximalIdeal R ^ 2 with hI
  set g := f - (C (constantCoeff f) + ∑ k, C (coeff (Finsupp.single k 1) f) * X k) with hg
  have hgm : π g ∈ maximalIdeal R ^ 2 := GlobalTheory.algHom_mem_pow_of_le_order π hz (two_le_order_sub_constant_add_linear f)
  have hCa : ∀ a : O, π (C a) = algebraMap O R a := by
    intro a
    rw [show (C a : MvPowerSeries σ O) = algebraMap O _ a by simp [MvPowerSeries.algebraMap_apply],
      AlgHom.commutes]
  set s := ∑ k ∈ Finset.univ.erase i, algebraMap O R (coeff (Finsupp.single k 1) f) * π (X k) with hs
  have hsum : π f = algebraMap O R (constantCoeff f) +
      algebraMap O R (coeff (Finsupp.single i 1) f) * π (X i) + s + π g := by
    have hf : f = C (constantCoeff f) + ∑ k, C (coeff (Finsupp.single k 1) f) * X k + g := by
      rw [hg]
      ring
    conv_lhs => rw [hf]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [map_add, map_sum, map_mul, hCa, hs]
    ring
  have hsI : s ∈ Ideal.span ((fun k => π (X k)) '' {k | k ≠ i}) := by
    refine Ideal.sum_mem _ (fun k hk => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, ?_, rfl⟩))
    exact Finset.ne_of_mem_erase hk
  have hsm : s ∈ maximalIdeal R :=
    Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (hz k))
  have hgm1 : π g ∈ maximalIdeal R := Ideal.pow_le_self two_ne_zero hgm
  have hcR : algebraMap O R (constantCoeff f) ∈ maximalIdeal R := by
    have h0 : algebraMap O R (constantCoeff f) =
        -(algebraMap O R (coeff (Finsupp.single i 1) f) * π (X i) + s + π g) := by
      rw [hf] at hsum
      linear_combination -hsum
    rw [h0]
    exact neg_mem (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hz i)) hsm) hgm1)
  have hcO : constantCoeff f ∈ maximalIdeal O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hcR ⊢
    exact fun hu => hcR (hu.map _)
  have hmain : algebraMap O R (coeff (Finsupp.single i 1) f) * π (X i) ∈ I := by
    have h0 : algebraMap O R (coeff (Finsupp.single i 1) f) * π (X i) =
        -(algebraMap O R (constantCoeff f) + s + π g) := by
      rw [hf] at hsum
      linear_combination -hsum
    rw [h0]
    refine neg_mem (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_)
    · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hcO))
    · exact Ideal.mem_sup_left (Ideal.mem_sup_left hsI)
    · exact Ideal.mem_sup_right hgm
  obtain ⟨v, hv⟩ := hi.map (algebraMap O R)
  have hx : π (X i) = ↑v⁻¹ * (↑v * π (X i)) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [hx, hv]
  exact I.mul_mem_left _ hmain
end UpperTheory.V.UnitaryThreeInertia
