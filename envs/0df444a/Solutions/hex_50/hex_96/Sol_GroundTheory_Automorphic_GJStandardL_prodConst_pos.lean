-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.prodConst_pos
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:44:15.47266+00:00
-- url     : https://prove2.me/submissions/cae6351b-8f7e-4ed3-9c6a-89b18af7c614

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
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
theorem solution (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]
    (μi : Measure (AdelicGLn.InfiniteAdelicGL K n)) [μi.IsHaarMeasure] : 0 < prodConst ν μi := by
  exact Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
