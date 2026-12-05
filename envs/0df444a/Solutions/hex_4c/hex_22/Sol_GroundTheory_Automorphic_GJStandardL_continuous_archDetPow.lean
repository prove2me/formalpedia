-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.continuous_archDetPow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:43:19.888533+00:00
-- url     : https://prove2.me/submissions/d33bc763-016e-4c73-b5a1-ac03932cdb60

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Theorems.hex_c7.hex_d9.Thm_GroundTheory_Automorphic_GJStandardL_archAbsDet_pos
import Theorems.hex_90.hex_d3.Thm_GroundTheory_Automorphic_GJStandardL_continuous_archAbsDet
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
theorem solution (s : ℂ) : Continuous fun x : AdelicGLn.InfiniteAdelicGL K n ↦ archDetPow x s := by
  exact (Complex.continuous_ofReal.comp continuous_archAbsDet).cpow continuous_const fun x ↦
    Complex.ofReal_mem_slitPlane.2 (archAbsDet_pos x)
