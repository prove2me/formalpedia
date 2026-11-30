-- Prove2me | solution 1 for GlobalTheory.exists_reduced_basis_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:38:11.497262+00:00
-- url     : https://prove2.me/submissions/111d65ab-8be5-447a-b58e-7070059dcd03

import Mathlib
import Definitions.hex_d9.hex_da.Def_ReciprocityTheory_ReducedBases_ExistsRedOf
import Definitions.hex_a4.hex_6f.Def_ReciprocityTheory_ReducedBases_PrefixProdGeOne
import Definitions.hex_d4.hex_00.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_IntegralModuleBases_NormGsoSqLeTwoPowMulOfValEqAdd
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReducedBasisOfLinearIndependent
import Theorems.hex_fe.hex_ed.Thm_GlobalTheory_abs_inner_le_of_isRed
import Theorems.hex_76.hex_09.Thm_GlobalTheory_abs_coeff_le_of_isRed
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_6a.hex_84.Thm_ReciprocityTheory_ReducedBases_T2_Q_eq
import Theorems.hex_ec.hex_c9.Thm_ReciprocityTheory_ReducedBases_T2_exists_red_of
import Theorems.hex_23.hex_59.Thm_ReciprocityTheory_ReducedBases_T2_fB_expand
import Theorems.hex_2c.hex_27.Thm_ReciprocityTheory_ReducedBases_T2_hlow_of
import Theorems.hex_17.hex_5d.Thm_ReciprocityTheory_ReducedBases_T2_li_basis
import Theorems.hex_97.hex_ad.Thm_ReciprocityTheory_ReducedBases_T2_polar_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul



set_option autoImplicit false
noncomputable section
open Finset Module Matrix
open scoped InnerProductSpace TensorProduct MatrixOrder ComplexOrder
open GlobalTheory
open ReciprocityTheory.ReducedBases ReciprocityTheory.ReducedBases.T2 ReciprocityTheory.ChartRestriction.G.AR.IntegralModuleBases
namespace GlobalTheory
theorem _root_.solution : ExistsBoundedBasis := by
  intro d A hA
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin d) (Fin d) ℝ, A = Bᴴ * B := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
    exact ⟨B, hB⟩
  obtain ⟨e, hr⟩ :=
    exists_red_of (fB B) (fun e => (li_basis A B hA hB e).2) (hlow_of A B hA hB)
  refine ⟨e, fun i μ => ?_, fun N hN α hα i => ?_⟩
  · have h := abs_inner_le_of_isRed _ hr (fun l => e.repr μ l) i
    rw [← fB_expand B e μ] at h
    rwa [polar_eq A B hB, polar_eq A B hB, real_inner_self_eq_norm_sq]
  · refine abs_coeff_le_of_isRed _ hr (fun l => (e.repr α l : ℝ))
      (by exact_mod_cast hN) (fun w => ?_) i
    have h := hα (-e.equivFun.symm w)
    rw [Q_eq A B hB, Q_eq A B hB, fB_expand B e, fB_expand B e] at h
    have e1 : ∀ l, ((e.repr (α + N • -e.equivFun.symm w) l : ℤ) : ℝ) =
        (e.repr α l : ℝ) - N * w l := by
      intro l
      have : e.repr (e.equivFun.symm w) l = w l := congrFun (e.equivFun.apply_symm_apply w) l
      rw [map_add, map_smul, map_neg, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, this]
      push_cast [smul_eq_mul]; ring
    simp only [e1] at h
    linarith
end GlobalTheory
