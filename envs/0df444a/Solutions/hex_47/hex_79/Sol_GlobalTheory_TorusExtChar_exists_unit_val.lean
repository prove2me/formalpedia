-- Prove2me | solution 1 for GlobalTheory.TorusExtChar.exists_unit_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:35:47.970108+00:00
-- url     : https://prove2.me/submissions/d3a31918-3b37-4ea0-8622-c7b7adfbb5e6

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_TorusExtChar_fn_ext_val
import Theorems.hex_09.hex_49.Thm_GlobalTheory_SymmetricSemicharacter_valueRules


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TorusExtChar
open CubeValues SymmetricSemicharacter FrameValue
namespace GlobalTheory.TorusExtChar
theorem _root_.solution (U : (Sp ℂ).Opens) (c : ℂ) (hc : ⊤ ≤ (𝟙 (Sp ℂ)) ⁻¹ᵁ U → c ≠ 0) :
    ∃ a : Γ(Sp ℂ, U)ˣ, ⊤ ≤ (𝟙 (Sp ℂ)) ⁻¹ᵁ U → valAt' (𝟙 (Sp ℂ)) U a.val = c := by
  by_cases hU : ⊤ ≤ (𝟙 (Sp ℂ)) ⁻¹ᵁ U
  · have v := fun a => (valueRules _ (𝟙 (Sp ℂ))).2.2.2.2.2 (𝟙 _) (Category.id_comp _) U a hU
    obtain ⟨e, he⟩ := (valueRules _ (𝟙 (Sp ℂ))).2.1 U hU
    have m : constFn (𝟙 (Sp ℂ)) U c * constFn (𝟙 (Sp ℂ)) U c⁻¹ = 1 := fn_ext_val fun _ => by
      rw [he, he, map_mul, ← he, ← he, v, v, map_one, mul_inv_cancel₀ (hc hU)]
    exact ⟨Units.mkOfMulEqOne _ _ m, fun _ => v c⟩
  · exact ⟨1, fun h => (hU h).elim⟩
end GlobalTheory.TorusExtChar
