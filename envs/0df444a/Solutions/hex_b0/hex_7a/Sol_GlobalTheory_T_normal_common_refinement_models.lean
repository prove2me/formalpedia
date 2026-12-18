-- Prove2me | solution 1 for GlobalTheory.T.normal_common_refinement_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:51:32.351757+00:00
-- url     : https://prove2.me/submissions/5de0c2c4-44ef-436c-b525-0866d6517b9b

import Mathlib
import Definitions.hex_d8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCommonRefinementModels
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ea.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCommonRefinementModelsStatement
import Theorems.hex_69.hex_e0.Thm_GlobalTheory_DomThird_exists_normal_dominating


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B B₁ B₂ : GlobalTheory.Vert.Model O) (f₁ : GlobalTheory.Vert.Model.Hom B₁ B) (f₂ : GlobalTheory.Vert.Model.Hom B₂ B), f₁.relDim = 0 → f₂.relDim = 0 → ∃ (B₃ : GlobalTheory.Vert.Model O) (h₁ : GlobalTheory.Vert.Model.Hom B₃ B₁) (h₂ : GlobalTheory.Vert.Model.Hom B₃ B₂), GlobalTheory.IsNormalScheme B₃.X ∧ h₁.relDim = 0 ∧ h₂.relDim = 0 ∧ h₁.f ≫ f₁.f = h₂.f ≫ f₂.f := by
  first | exact @GlobalTheory.DomThird.exists_normal_dominating | exact GlobalTheory.DomThird.exists_normal_dominating | (intros; apply GlobalTheory.DomThird.exists_normal_dominating <;> assumption)
end _root_.GlobalTheory.T
