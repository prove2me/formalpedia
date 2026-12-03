-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.satakeTransform_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T04:52:17.236234+00:00
-- url     : https://prove2.me/submissions/67deccd5-88aa-4d68-9d4a-f106175b5468

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Theorems.hex_94.hex_95.Thm_GroundTheory_Automorphic_Spherical_normalize_injective
import Theorems.hex_05.hex_50.Thm_GroundTheory_Automorphic_Spherical_satakeHom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa Parabolic HeckeAlgebra AddMonoidAlgebra
open scoped NNReal
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution : Function.Injective (satakeTransform μ (F := F) (n := n)) :=
  (normalize_injective (F := F)).comp satakeHom_injective
end GroundTheory.Automorphic.Spherical
