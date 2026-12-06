-- Prove2me | solution 2 for GroundTheory.Automorphic.GJStandardL.continuous_archAbsDet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:45:53.349174+00:00
-- url     : https://prove2.me/submissions/acb562ed-535b-42ba-9e90-6485bf54cb54

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Theorems.hex_fb.hex_71.Thm_GroundTheory_Automorphic_GJStandardL_continuous_det_infiniteAdelicGL
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology Metric IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution : Continuous (archAbsDet (K := K) (n := n)) := by
  refine continuous_finsetProd _ fun w _ ↦ ?_
  have h : Continuous fun x : AdelicGLn.InfiniteAdelicGL K n ↦
      (x : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)).det w :=
    (continuous_apply (A := fun v : InfinitePlace K ↦ v.Completion) w).comp continuous_det_infiniteAdelicGL
  exact (continuous_norm.comp h).pow _
end GroundTheory.Automorphic.GJStandardL
