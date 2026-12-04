-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.centralHaarConst_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:13:32.858151+00:00
-- url     : https://prove2.me/submissions/0b7155ba-1347-4fff-bde6-fe70e15e86a2

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (hn : 0 < n) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution : 0 < centralHaarConst hn μ ν :=
  Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
end GroundTheory.Automorphic.GJGlobal
