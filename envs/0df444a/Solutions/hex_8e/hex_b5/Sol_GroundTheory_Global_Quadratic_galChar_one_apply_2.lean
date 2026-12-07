-- Prove2me | solution 2 for GroundTheory.Global.Quadratic.galChar_one_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:34:49.318631+00:00
-- url     : https://prove2.me/submissions/68ce39c5-b7bc-4504-98d0-9373db71dc7f

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology Complex NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
theorem solution : galChar K 1 = 1 := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
