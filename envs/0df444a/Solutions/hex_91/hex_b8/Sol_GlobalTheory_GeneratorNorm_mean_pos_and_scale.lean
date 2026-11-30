-- Prove2me | solution 1 for GlobalTheory.GeneratorNorm.mean_pos_and_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:23:56.789071+00:00
-- url     : https://prove2.me/submissions/fd7d2200-8dbc-45a0-9269-a7aa9f53dd79

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2FamilyUniformCompare
import Theorems.hex_67.hex_04.Thm_GlobalTheory_GeneratorNorm_mean_eq
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_eq_zero_of_latticeMean_eq_zero
import Theorems.hex_3f.hex_bd.Thm_GlobalTheory_latticeMean_comp_equiv
import Theorems.hex_d5.hex_5a.Thm_GlobalTheory_latticeMean_const_mul
import Theorems.hex_84.hex_ad.Thm_GlobalTheory_latticeMean_nonneg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.GeneratorNorm
open MeasureTheory
variable {g : ℕ} {ι L : Type} [AddCommGroup L]
namespace GlobalTheory.GeneratorNorm
theorem _root_.solution (Λ Λ' : AddSubgroup (Fin g → ℂ)) (dP : DiscreteTopology Λ) (dP' : DiscreteTopology Λ')
    (sP : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (sP' : Submodule.span ℝ (Λ' : Set (Fin g → ℂ)) = ⊤)
    (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (hh : ∀ x, h x ∈ Λ' ↔ x ∈ Λ)
    {Fd Fd' : Set (Fin g → ℂ)} (hF : IsAddFundamentalDomain Λ Fd volume) (hF' : IsAddFundamentalDomain Λ' Fd' volume)
    {f f' : (Fin g → ℂ) → ℝ} (t : ℝ) (hc : Continuous f) (h0 : ∀ x, 0 ≤ f x) (hne : ∃ x, f x ≠ 0)
    (hf : ∀ a ∈ Λ, ∀ x, f (x + a) = f x) (hff : ∀ x, f' (h x) = t * f x) :
    0 < (∫ z in Fd, f z) / (volume Fd).toReal ∧
      (∫ z in Fd', f' z) / (volume Fd').toReal = t * ((∫ z in Fd, f z) / (volume Fd).toReal) := by
  haveI : DiscreteTopology Λ.toIntSubmodule := dP
  haveI : DiscreteTopology Λ'.toIntSubmodule := dP'
  haveI : IsZLattice ℝ Λ.toIntSubmodule := ⟨sP⟩
  haveI : IsZLattice ℝ Λ'.toIntSubmodule := ⟨sP'⟩
  have hf' : ∀ a ∈ Λ', ∀ x, f' (x + a) = f' x := fun a ha x => by
    obtain ⟨a, rfl⟩ := h.surjective a
    obtain ⟨x, rfl⟩ := h.surjective x
    rw [← map_add, hff, hff, hf a ((hh a).1 ha)]
  rw [mean_eq Λ hF hf, mean_eq Λ' hF' hf']
  refine ⟨lt_of_le_of_ne (latticeMean_nonneg _ h0) fun e => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne
    exact hx (congrFun (eq_zero_of_latticeMean_eq_zero _ hc h0 hf e.symm) x)
  · rw [← latticeMean_comp_equiv Λ.toIntSubmodule Λ'.toIntSubmodule
      (h.restrictScalars ℝ).toContinuousLinearEquiv hh hf', ← latticeMean_const_mul]
    exact congrArg _ (funext hff)
end GlobalTheory.GeneratorNorm
