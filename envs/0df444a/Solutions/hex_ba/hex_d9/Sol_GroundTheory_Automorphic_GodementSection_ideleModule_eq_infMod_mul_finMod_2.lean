-- Prove2me | solution 2 for GroundTheory.Automorphic.GodementSection.ideleModule_eq_infMod_mul_finMod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:22:45.280173+00:00
-- url     : https://prove2.me/submissions/64a14b74-ff14-418d-9dd3-b71fa4ee618f

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
theorem solution (x : IdeleGroup K) :
    (ideleModule K x : ℝ) = infMod (toInfinite K x) * finMod (toFinite K x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
