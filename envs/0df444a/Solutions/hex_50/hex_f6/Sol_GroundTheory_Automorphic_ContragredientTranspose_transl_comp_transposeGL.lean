-- Prove2me | solution 1 for GroundTheory.Automorphic.ContragredientTranspose.transl_comp_transposeGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:05:34.878333+00:00
-- url     : https://prove2.me/submissions/681a1c20-0b18-4a45-a395-f6739617e118

import Mathlib
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_90.hex_e1.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_MatrixSimilarity
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Theorems.hex_ee.hex_52.Thm_GroundTheory_Automorphic_ContragredientTranspose_thetaC_thetaC
import Theorems.hex_ef.hex_65.Thm_GroundTheory_Automorphic_ContragredientTranspose_thetaC_inv
import Theorems.hex_0f.hex_34.Thm_P2M_GroundTheory_Automorphic_ContragredientTranspose_transposeGL_smul__830060f4e8c6
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open Set Filter Topology MulAction Matrix GroundTheory.Automorphic.Whittaker
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
omit [TopologicalSpace F] [IsTopologicalRing F]
namespace GroundTheory.Automorphic.ContragredientTranspose
theorem _root_.solution (h : ConjAct (GL (Fin n) F)) (f : GL (Fin n) F → ℂ) :
    (fun x => transl h f (transposeGL x)) = transl (thetaC h) (fun x => f (transposeGL x)) := by
  funext x
  rw [transl_apply, transl_apply, transposeGL_smul', thetaC_inv, thetaC_thetaC]
end GroundTheory.Automorphic.ContragredientTranspose
