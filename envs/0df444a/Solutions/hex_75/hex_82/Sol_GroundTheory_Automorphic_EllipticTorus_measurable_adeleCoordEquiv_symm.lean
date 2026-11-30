-- Prove2me | solution 1 for GroundTheory.Automorphic.EllipticTorus.measurable_adeleCoordEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:15:13.676006+00:00
-- url     : https://prove2.me/submissions/187a8311-9b7a-49e6-b070-83bcbb148c1e

import Mathlib
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
open GroundTheory.Automorphic.EllipticTorus
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace GroundTheory.Automorphic.EllipticTorus
theorem _root_.solution : Measurable (adeleCoordEquiv K L).symm :=
  continuous_adeleCoordEquiv_symm.measurable
end GroundTheory.Automorphic.EllipticTorus
