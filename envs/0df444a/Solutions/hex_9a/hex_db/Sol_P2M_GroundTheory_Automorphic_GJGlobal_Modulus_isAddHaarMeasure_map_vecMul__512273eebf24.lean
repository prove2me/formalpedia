-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GJGlobal_Modulus_isAddHaarMeasure_map_vecMul__512273eebf24
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:52:43.143133+00:00
-- url     : https://prove2.me/submissions/29ea1f79-361e-4032-8392-89037c13ae55

import Mathlib
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus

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
theorem _root_.solution (g : GL (Fin n) 𝔸[K]) :
    ((adeleMeasurePi K (ι := Fin n)).map fun x => x ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K])).IsAddHaarMeasure :=
  isAddHaarMeasure_map (adeleMeasurePi K) (vecMulAddHom' g) (vecMulHomeomorph g).continuous
    (vecMulHomeomorph g).surjective (vecMulHomeomorph g).isClosedEmbedding.tendsto_cocompact
end GroundTheory.Automorphic.GJGlobal.Modulus
