-- Prove2me | solution 1 for PositivityTheory.RgBcC.CxbDer.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:31:06.953136+00:00
-- url     : https://prove2.me/submissions/7b1918e3-5d81-45bf-85ec-1f6a34006d84

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_5f.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_SumSingleSmul
import Theorems.hex_64.hex_f3.Thm_PositivityTheory_RgBcC_CxbDer_Dop_algebraMap
import Theorems.hex_f5.hex_2b.Thm_P2M_PositivityTheory_RgBcC_CxbDer_Dop___mul_56beeddd8301
import Theorems.hex_e5.hex_be.Thm_PositivityTheory_RgBcC_CxbDer_Phi_apply
import Theorems.hex_c5.hex_b5.Thm_PositivityTheory_RgBcC_CxbDer_mvL_apply
import Theorems.hex_5b.hex_4b.Thm_P2M_PositivityTheory_RgBcC_CxbDer_mv_one__7e39dc1021aa
import Theorems.hex_34.hex_cb.Thm_PositivityTheory_RgBcC_CxbDer_F_one
import Theorems.hex_4e.hex_b7.Thm_P2M_PositivityTheory_RgBcC_CxbDer_F___mul_2616a6d3970d
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxbDer
open PositivityTheory.RgBcC
variable {n : ℕ}
set_option maxHeartbeats 800000
namespace PositivityTheory.RgBcC.CxbDer
theorem _root_.solution (y : abelian₂ n) : ContDiff ℂ ∞ (F y) ∧
    ∃ L : X n →L[ℂ] (Finset (Md n) → ℂ), HasFDerivAt (F y) L (one' n) ∧ ∀ B, L B = (fb n).equivFun (Dop B y) := by
  refine CliffordAlgebra.left_induction _ ?_ ?_ ?_ y
  · intro r
    have hF : F (algebraMap ℂ (abelian₂ n) r) = fun _ => (fb n).equivFun (algebraMap ℂ (abelian₂ n) r) := by
      funext g
      unfold F
      rw [AlgHom.commutes]
    refine ⟨?_, 0, ?_, fun B => ?_⟩
    · rw [hF]
      exact contDiff_const
    · rw [hF]
      exact hasFDerivAt_const _ _
    · rw [ContinuousLinearMap.zero_apply, Dop_algebraMap, map_zero]
  · rintro x z ⟨hxc, Lx, hxd, hxL⟩ ⟨hzc, Lz, hzd, hzL⟩
    have hF : F (x + z) = fun g => F x g + F z g := by
      funext g
      unfold F
      rw [map_add, map_add]
    refine ⟨?_, Lx + Lz, ?_, fun B => ?_⟩
    · rw [hF]
      exact hxc.add hzc
    · rw [hF]
      exact hxd.add hzd
    · rw [ContinuousLinearMap.add_apply, hxL, hzL, map_add, map_add]
  · rintro x m ⟨hxc, Lx, hxd, hxL⟩
    rw [F_ι_mul]
    have hd := (Phi n).hasFDerivAt_of_bilinear (mvL m).hasFDerivAt hxd
    have hc : ContDiff ℂ ∞ (fun g => Phi n (mvL m g) (F x g)) :=
      ContDiff.clm_apply ((Phi n).contDiff.comp (mvL m).contDiff) hxc
    refine ⟨hc, _, hd, fun B => ?_⟩
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.precompL_apply, mvL_apply, mvL_apply, mv_one', F_one,
      hxL, Phi_apply, Phi_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, Dop_ι_mul, map_add,
      add_comm]
end PositivityTheory.RgBcC.CxbDer
