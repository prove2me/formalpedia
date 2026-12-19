-- Prove2me | solution 1 for CVQKD.Components.opticalCoeff_record_product
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:46.055717+00:00
-- url     : https://prove2.me/submissions/2f8e2b17-f7c7-4eae-aacc-2bcfee3f5888

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

section
/-! Optical coefficient products and the exact positive Bob normalization.
All products refer to comparison components and retain the conjugated record. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

private theorem recordCopy_norm_sq (n : ℕ) (x : Outcome n) (i : Fin n) :
    ‖recordCopy n x i‖ ^ 2 = ‖x i‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique, recordCopy_apply]

private theorem outcomeOccupationWeight_product (n : ℕ) (d : Occupation (Fin n)) :
    occupationWeight d = ∏ i, occupationWeight (outcomeOccupationCopies n d i) := by
  simp only [occupationWeight, occupationFactorial_prod, Nat.cast_prod, Fintype.prod_unique,
    outcomeOccupationCopies_apply]
  exact Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _)

private theorem opticalNormalization_product (n : ℕ) (x : Outcome n) :
    (Real.exp (-‖x‖ ^ 2 / 2) : ℂ) =
      ∏ i, (Real.exp (-‖recordCopy n x i‖ ^ 2 / 2) : ℂ) := by
  simp_rw [recordCopy_norm_sq]
  simp only [PiLp.norm_sq_eq_of_L2, ← Finset.sum_neg_distrib,
    Finset.sum_div, Real.exp_sum, Complex.ofReal_prod]
end CVQKD.Components
end

/-! Optical coefficient products and the exact positive Bob normalization.
All products refer to comparison components and retain the conjugated record. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem solution (n : ℕ) (x : Outcome n) (d : Occupation (Fin n)) :
    opticalCoeff x d = ∏ i, opticalCoeff (recordCopy n x i) (outcomeOccupationCopies n d i) := by
  simp only [opticalCoeff, exponentialCoeff]
  rw [opticalNormalization_product, outcomeOccupationWeight_product]
  simp only [Fintype.prod_unique, recordCopy_apply, outcomeOccupationCopies_apply,
    Finset.prod_mul_distrib, Finset.prod_div_distrib, Complex.ofReal_prod]
