-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Modulus.measurableSet_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:16:03.493122+00:00
-- url     : https://prove2.me/submissions/135000c5-0d66-4e1e-b5dd-a11745862dee

import Mathlib
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Theorems.hex_ae.hex_a8.Thm_GroundTheory_Automorphic_GJGlobal_Modulus_isClosed_unitBall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal GroundTheory.Automorphic.GJGlobal.Modulus
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal.Modulus
theorem _root_.solution : MeasurableSet (unitBall : Set (Fin n → 𝔸[K])) :=
  isClosed_unitBall.measurableSet
end GroundTheory.Automorphic.GJGlobal.Modulus
