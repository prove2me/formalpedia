-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.continuous_archAbsDet
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:40:27.280673+00:00
-- url     : https://prove2.me/submissions/c53cf734-2459-40ef-b0f4-bfb61062578b

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Theorems.hex_fb.hex_71.Thm_GroundTheory_Automorphic_GJStandardL_continuous_det_infiniteAdelicGL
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
theorem solution : Continuous (archAbsDet (K := K) (n := n)) := by
  refine continuous_finsetProd _ fun w _ ↦ ?_
  have h : Continuous fun x : AdelicGLn.InfiniteAdelicGL K n ↦
      (x : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)).det w :=
    (continuous_apply (A := fun v : InfinitePlace K ↦ v.Completion) w).comp continuous_det_infiniteAdelicGL
  exact (continuous_norm.comp h).pow _
