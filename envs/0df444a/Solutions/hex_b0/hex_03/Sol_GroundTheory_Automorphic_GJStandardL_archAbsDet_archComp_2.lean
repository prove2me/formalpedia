-- Prove2me | solution 2 for GroundTheory.Automorphic.GJStandardL.archAbsDet_archComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:12.231565+00:00
-- url     : https://prove2.me/submissions/704fda43-1ce6-40eb-b07b-f4f892d8e83f

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Theorems.hex_ee.hex_bc.Thm_GroundTheory_Automorphic_GJStandardL_det_archMat
import Theorems.hex_c6.hex_f6.Thm_GroundTheory_Automorphic_GJStandardL_coe_archComp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) :
    archAbsDet (archComp K n g) =
      ∏ w : InfinitePlace K, ‖((g : Matrix (Fin n) (Fin n) 𝔸[K]).det).1 w‖ ^ w.mult := by
  rw [archAbsDet, coe_archComp, det_archMat]
end GroundTheory.Automorphic.GJStandardL
