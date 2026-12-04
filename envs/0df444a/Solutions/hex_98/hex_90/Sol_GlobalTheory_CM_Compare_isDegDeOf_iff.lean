-- Prove2me | solution 1 for GlobalTheory.CM.Compare.isDegDeOf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:21:30.923502+00:00
-- url     : https://prove2.me/submissions/c24173b6-a80f-4863-a1b5-dedc56cbdfcf

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_36.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosKeyArchAt
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Theorems.hex_f6.hex_16.Thm_GlobalTheory_CM_Compare_isThetaDeg_iff
import Theorems.hex_f5.hex_d2.Thm_GlobalTheory_CM_Compare_exists_key_iff
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Compare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CM.Compare
theorem _root_.solution (P : Out.PolAV (Sp (𝓞 K))) (δ : ℝ) :
    (∃ (F : GenFib P) (hg : _) (rig : _) (hr : _) (th : _) (hth : _), IsThetaDeg (F.key hg rig hr th hth) δ) ↔
      LogarithmicDifferentialCharacter.IsDegDeOf P δ := by
  constructor
  · rintro ⟨F, hg, rig, hr, th, hth, h⟩
    exact ⟨_, F.φ, F.fib, (isThetaDeg_iff _ _).1 h⟩
  · rintro ⟨x, φ, h, hδ⟩
    obtain ⟨F, hg, rig, hr, th, hth, rfl⟩ := (exists_key_iff P x).2 ⟨φ, h⟩
    exact ⟨F, hg, rig, hr, th, hth, (isThetaDeg_iff _ _).2 hδ⟩
end GlobalTheory.CM.Compare
