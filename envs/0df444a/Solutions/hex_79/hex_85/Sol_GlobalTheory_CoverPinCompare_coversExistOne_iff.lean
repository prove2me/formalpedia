-- Prove2me | solution 1 for GlobalTheory.CoverPinCompare.coversExistOne_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:20:20.889729+00:00
-- url     : https://prove2.me/submissions/21ba8c58-0eb2-4790-89b4-4d984303bc3e

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_df.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RayContainment
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_e2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjectiveOfLaws
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Theorems.hex_2e.hex_e3.Thm_GlobalTheory_CoverPinCompare_coverPin_iff_covPin
import Theorems.hex_95.hex_7e.Thm_GlobalTheory_CoverPinCompare_exists_star
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CoverPinCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RayContainment
open GlobalTheory.ClsVal.Cmp (OverBase overBase_of_ne eq_incl coe_incl spMap_comp')
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
section Pins
variable [StarRing (𝓞 E)]
variable {Tup : Type} (σ : c.F →+* ℂ) (Q : Tup → Finset (Ideal (𝓞 E))) (xi : Tup → (Ideal (𝓞 E) →*₀ c.F))
  (I : Tup → Ideal (𝓞 E))
theorem exists_iff (hs : ∀ a : 𝓞 E, star a = H.bar a) (ho : Odd (Dw.p + Dw.q)) (hA : l.A = 1)
    (hg : ∀ t, IsTwist H (Q t) (xi t) ∧ Nat.Coprime (primeUnder (Q t)) l.M) :
    (∃ dδ : Tup → DeltaDat Xo c n, ∀ t, IsPinnedCover₂ (dδ t) σ (Q t) (xi t) (I t)) ↔
      ∃ dδ : Tup → DeltaDat Xo c n, CovPin Xo c dδ ∧ ∀ t, (dδ t).pd = primeUnder (Q t) ∧ (dδ t).I = I t ∧
        XiValues (dδ t) σ (modulus H (Q t)) (xi t) := by
  constructor
  · rintro ⟨dδ, h⟩
    obtain ⟨h1, h2⟩ := (coverPin_iff_covPin σ Q xi I hs ho hA hg dδ).1 h
    exact ⟨dδ, h1, fun t => ⟨(h2 t).1, (h2 t).2.1, (h2 t).2.2.1⟩⟩
  · rintro ⟨dδ, h1, h2⟩
    exact ⟨fun t => { dδ t with φδ := fun _ => 1 }, (coverPin_iff_covPin σ Q xi I hs ho hA hg _).2
      ⟨h1, fun t => ⟨(h2 t).1, (h2 t).2.1, (h2 t).2.2, rfl⟩⟩⟩
end Pins
end GlobalTheory.CoverPinCompare
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverPinCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RayContainment
open GlobalTheory.ClsVal.Cmp (OverBase overBase_of_ne eq_incl coe_incl spMap_comp')
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
theorem solution : CoversExistOne ↔ CoversExistOverPin := by
  constructor
  · intro h E _ _ _ H Dw l Xo c σ n Tup Q xi hA ho hσ hg
    obtain ⟨s, hs⟩ := exists_star H
    obtain ⟨h1, h2⟩ := h E H Dw l Xo c σ n Tup Q xi hA hs ho hσ hg
    exact ⟨h1, fun I hI => (exists_iff σ Q xi I hs ho hA fun t => ⟨(hg t).2.1, (hg t).2.2.1⟩).1 (h2 I hI)⟩
  · intro h E _ _ _ _ H Dw l Xo c σ n Tup Q xi hA hs ho hσ hg
    obtain ⟨h1, h2⟩ := h E H Dw l Xo c σ n Tup Q xi hA ho hσ hg
    exact ⟨h1, fun I hI => (exists_iff σ Q xi I hs ho hA fun t => ⟨(hg t).2.1, (hg t).2.2.1⟩).2 (h2 I hI)⟩
