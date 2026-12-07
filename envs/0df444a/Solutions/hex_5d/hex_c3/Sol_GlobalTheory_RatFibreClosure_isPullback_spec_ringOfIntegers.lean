-- Prove2me | solution 1 for GlobalTheory.RatFibreClosure.isPullback_spec_ringOfIntegers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:42:04.211347+00:00
-- url     : https://prove2.me/submissions/4d07867d-5ed9-4ad9-914c-8d2f00fc796d

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_de.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineBundleIntersectionNumberGroundFieldChange
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveModelRationalDegree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo
open GlobalTheory.LB (toMod)
open GlobalTheory.VB (degOfRank)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatFibreClosure
namespace GlobalTheory.RatFibreClosure
theorem _root_.solution (F : Type) [Field F] [NumberField F] :
    IsPullback (spMap (algebraMap (𝓞 F) F)) (spMap (algebraMap ℚ F))
      (spMap (Int.castRingHom (𝓞 F))) (spMap (Int.castRingHom ℚ)) := by
  have h : Algebra.IsPushout ℤ (𝓞 F) ℚ F :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors ℤ) ℚ).1 inferInstance
  have h' := (CommRingCat.isPushout_iff_isPushout (R := ℤ) (R' := 𝓞 F) (S := ℚ) (S' := F)).2 h
  exact isPullback_SpecMap_of_isPushout _ _ _ _ h'
end GlobalTheory.RatFibreClosure
