-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StandardDualGraphModel_modelMap_comp_graphMap_ac556f28fa39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:47:55.830585+00:00
-- url     : https://prove2.me/submissions/b406e0ee-decb-41cf-92d7-5c6db8d8e6ba

import Mathlib
import Definitions.hex_24.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_DualStdModelField
import Definitions.hex_ff.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdImageBot
import Definitions.hex_3e.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdGraphModel
import Theorems.hex_c0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_StandardDualGraphModel_mConeMap_linForm_108915a82d83
import Theorems.hex_23.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_StandardDualGraphModel_coneLift_mk_fc8d5b72f0f1
import Theorems.hex_9e.hex_24.Thm_P2M_GroundTheory_Heights__Heights_StandardDualImageBottom_aeval_linForm_02446fc9a431


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StandardDualGraphModel
open StandardDualImageBottom
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T]
namespace GroundTheory.Heights₂.Heights.StandardDualGraphModel
theorem _root_.solution [DecidableEq T]
    (b : Module.Basis T ℤ (dualLattice (HermLattice.standard K i))) :
    (modelMap b).comp (graphMap (dualIdeal b) (linForm (ι₂ := PBlk i) (dualStdCoordMat b))) =
      (eval₂Hom (Int.castRingHom (dualStdModelField K i)) (dualStdModelPt b) :
        MRing (Sum.elim (dualBlocks T) (PBlk i)) →+* dualStdModelField K i) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp) ?_
  rintro ⟨(u | u), j⟩ <;> cases u
  · simp [graphMap, modelMap, coneLift_mk, dualStdModelPt, dualStdModelEmb, dualStdModelS,
      mConeMap]
  · have h := mConeMap_linForm b ⟨(), j⟩
    rw [aeval_linForm] at h
    simp only [RingHom.comp_apply, graphMap, eval₂Hom_X', modelMap, map_mul, map_C, map_X, coneLift_mk, h,
      dualStdModelPt, dualStdModelEmb, dualStdModelS, dualStdModelT, genPt]
end GroundTheory.Heights₂.Heights.StandardDualGraphModel
