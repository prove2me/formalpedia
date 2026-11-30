-- Prove2me | solution 1 for GroundTheory.Automorphic.isHilbertSchmidt_of_ae_eq_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:36:27.32404+00:00
-- url     : https://prove2.me/submissions/30453cfa-781f-4cb3-8de3-aafea433aa83

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_4b.hex_54.Thm_GroundTheory_Automorphic_enorm_inner_comm
import Theorems.hex_4c.hex_e5.Thm_GroundTheory_Automorphic_enorm_sq_eq_tsum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply



set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace GroundTheory.Automorphic
theorem _root_.solution (T : H →L[ℂ] Lp ℂ 2 ν) (e : X → StrongDual ℂ H) (B : ℝ)
    (hB : ∀ x, ‖e x‖ ≤ B) (hT : ∀ v, T v =ᵐ[ν] fun x => e x v) : IsHilbertSchmidt T := by
  set b := stdHilbertBasis ℂ H
  have hpt : ∀ x, ∑' i, ‖e x (b i)‖ₑ ^ 2 ≤ ENNReal.ofReal B ^ 2 := by
    intro x
    set k := (InnerProductSpace.toDual ℂ H).symm (e x)
    have hk : ∀ w, e x w = ⟪k, w⟫_ℂ := fun w => (InnerProductSpace.toDual_symm_apply).symm
    have hkn : ‖k‖ = ‖e x‖ := LinearIsometryEquiv.norm_map _ _
    calc ∑' i, ‖e x (b i)‖ₑ ^ 2 = ∑' i, ‖⟪b i, k⟫_ℂ‖ₑ ^ 2 := by
          congr 1; ext i; rw [hk, enorm_inner_comm]
      _ = ‖k‖ₑ ^ 2 := (enorm_sq_eq_tsum b k).symm
      _ ≤ ENNReal.ofReal B ^ 2 := by
          gcongr
          rw [← ofReal_norm, hkn]
          exact ENNReal.ofReal_le_ofReal (hB x)
  have hmeas : ∀ i, AEMeasurable (fun x => ‖e x (b i)‖ₑ ^ 2) ν := fun i =>
    ((Lp.aestronglyMeasurable (T (b i))).enorm.pow_const 2).congr
      ((hT (b i)).mono fun x hx => by simp only [hx])
  unfold IsHilbertSchmidt
  calc hsNormSq T = ∑' i, ‖T (b i)‖ₑ ^ 2 := rfl
    _ = ∑' i, ∫⁻ x, ‖e x (b i)‖ₑ ^ 2 ∂ν := by
        congr 1; ext i
        rw [Lp.enorm_def, L2Kernel.eLpNorm_two_sq]
        exact lintegral_congr_ae ((hT (b i)).mono fun x hx => by simp only [hx])
    _ ≤ ∫⁻ x, ∑' i, ‖e x (b i)‖ₑ ^ 2 ∂ν := by
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun F => ?_
        rw [← lintegral_finsetSum' F fun i _ => hmeas i]
        exact lintegral_mono fun x => ENNReal.sum_le_tsum F
    _ ≤ ∫⁻ _, ENNReal.ofReal B ^ 2 ∂ν := lintegral_mono hpt
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (by simp) (measure_lt_top ν univ)
end GroundTheory.Automorphic
