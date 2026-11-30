-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_AltSumDet_proof_b64d36291b49
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:43:22.446433+00:00
-- url     : https://prove2.me/submissions/4b9092b4-1990-4c91-8d60-ef4d6e2401df

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
import Definitions.hex_a1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAltSumDet
import Theorems.hex_59.hex_58.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_AltSumDet_altForm_apply_61a0d4d441e6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.AltSumDet
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.AltSumDet
theorem _root_.solution : AltSumDet.Statement := by
  intro N r V A M _ hV
  let g : (Fin r → ℂ) [⋀^Fin r]→ₗ[ℂ] ℂ := (altForm N r V hV).compLinearMap A.mulVecLin
  have key := congrArg (fun F : (Fin r → ℂ) [⋀^Fin r]→ₗ[ℂ] ℂ => F (fun b a => M a b))
    (AlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Fin r)) g)
  have hdet : (Pi.basisFun ℂ (Fin r)).det (fun b a => M a b) = M.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have h1 : g (fun b a => M a b) = ∑ q, (∏ a, (A * M) (q a) a) * V q := by
    simp only [g, AlternatingMap.compLinearMap_apply, altForm_apply, Matrix.mulVecLin_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
  have h2 : g (Pi.basisFun ℂ (Fin r)) = ∑ q, (∏ a, A (q a) a) * V q := by
    simp only [g, AlternatingMap.compLinearMap_apply, altForm_apply, Matrix.mulVecLin_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [Pi.basisFun_apply]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, hdet] at key
  rw [← h1, ← h2, key, mul_comm]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.AltSumDet
