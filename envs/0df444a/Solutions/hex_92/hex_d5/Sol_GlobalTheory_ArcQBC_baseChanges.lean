-- Prove2me | solution 1 for GlobalTheory.ArcQBC.baseChanges
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:17:44.539246+00:00
-- url     : https://prove2.me/submissions/446160f5-0fbc-4ca2-b9b7-703be1888d6e

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Theorems.hex_42.hex_c7.Thm_GlobalTheory_ArcQBC_existsUnique_letBC
import Theorems.hex_8e.hex_a1.Thm_GlobalTheory_ArcQBC_gtTanR_of_letBC
import Theorems.hex_73.hex_5e.Thm_GlobalTheory_ArcQBC_existsUnique_thBC
import Theorems.hex_50.hex_e7.Thm_GlobalTheory_ArcQBC_thNZ_of_thBC
import Theorems.hex_2f.hex_94.Thm_GlobalTheory_ArcPull_exists_isBC
import Theorems.hex_e4.hex_61.Thm_GlobalTheory_ArcPull_exists_witness_powerSeries
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcQBC
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
namespace GlobalTheory.ArcQBC
theorem _root_.solution : Out.Laws → Out.Laws2 → Out.UnifBaseChangeSt → Out.Laws5 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (A A' : Type) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CommRing A'] [IsDomain A'] [IsPrincipalIdealRing A'] (b : O →+* A) (a : ArcIn Dw l β A b) (f : A →+* A'), Function.Injective f → ∀ b' : O →+* A', b' = f.comp b → (∃ (a' : ArcIn Dw l β A' b') (p : Out.IsPullDeg f a.D₀ a'.D₀), InBC f a a' p) ∧ ∀ (a' : ArcIn Dw l β A' b') (p : Out.IsPullDeg f a.D₀ a'.D₀), InBC f a a' p → (∀ (χ : Sp (PowerSeries A) ⟶ Y.X) (W : Wit Y a χ), ∃ W' : Wit Y a' (spMap (PowerSeries.map f) ≫ χ), WitBC f p W W') ∧ (∀ ν, ∃! ν', LetBC p ν ν') ∧ (∀ ν ν', LetBC p ν ν' → GtTanR ν → GtTanR ν') ∧ (∀ th, ∃! th', ThBC p th th') ∧ ∀ th th', ThBC p th th' → ThNZ th → ThNZ th' := by
  intro hL _ hU h5 E _ _ _ H Dw l Xo c O _ β Y A A' _ _ _ _ _ _ b a f hf b' hb'
  subst hb'
  refine ⟨?_, fun a' p h => ⟨fun χ W => ?_, existsUnique_letBC p hL.globalFns,
    fun ν ν' => gtTanR_of_letBC p hL.globalFns, existsUnique_thBC p, fun th th' => thNZ_of_thBC p⟩⟩
  · obtain ⟨a', p, h, -⟩ := ArcPull.exists_isBC hL.polBaseChange hL.globalFns a f hf
    exact ⟨a', p, rfl, h.xe_smul, h.be_eq, h.act, h.eta, h.etaA⟩
  · obtain ⟨-, h₁, h₂, h₃, h₄, h₅⟩ := h
    exact ArcPull.exists_witness_powerSeries hL.globalFns hL.polBaseChange hU h5 ⟨h₁, h₂, h₃, h₄, h₅⟩ W
end GlobalTheory.ArcQBC
