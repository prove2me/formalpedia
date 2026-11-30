-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KerFc.adjSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:29:17.395131+00:00
-- url     : https://prove2.me/submissions/b2865199-764c-40bb-84f2-457ed7a75238

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_f6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelAdjointSmooth
import Theorems.hex_a1.hex_45.Thm_GlobalTheory_CompanionTheory_KerFc_adjoint_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
namespace GlobalTheory.CompanionTheory.KerFc
theorem _root_.solution : AdjSmooth := by
  intro W V _ _ _ _ _ _ A s hA
  have hEq : (fun y => ContinuousLinearMap.adjoint (A y)) = fun y =>
      ∑ i, innerSmulRightR (stdOrthonormalBasis ℂ V i) (A y (stdOrthonormalBasis ℂ V i)) := by
    funext y
    exact adjoint_eq_sum (A y)
  rw [hEq]
  refine ContDiffOn.sum fun i _ => ?_
  exact (innerSmulRightR (stdOrthonormalBasis ℂ V i)).contDiff.comp_contDiffOn (hA _)
end GlobalTheory.CompanionTheory.KerFc
