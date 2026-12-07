-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilGaussNon.ball_integrals_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:39:41.807158+00:00
-- url     : https://prove2.me/submissions/ddcc1fe5-a290-48d0-be9f-999b959e6c6d

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_5d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormWeilConstantValue
import Theorems.hex_1f.hex_40.Thm_GlobalTheory_CompanionTheory_WeilGaussNon_radius_le
import Theorems.hex_6e.hex_00.Thm_GlobalTheory_CompanionTheory_WeilGaussNon_ball_sum_eq_zero
import Theorems.hex_ac.hex_84.Thm_GlobalTheory_CompanionTheory_WeilSB_valuativeExtension_of_continuous
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_normUnits



set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilGaussNon
namespace GlobalTheory.CompanionTheory.WeilGaussNon
theorem _root_.solution : (∀ (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)], Continuous (algebraMap F E) → ∀ a : Fˣ, a ∉ (normUnits F E).range → ∃ κ : ENNReal, κ ≠ ⊤ ∧ ∀ S : Set F, MeasurableSet S →
  haarIntegers E ((Algebra.norm F : E → F) ⁻¹' S) + (modulus (a : F) : ENNReal) * haarIntegers E ((fun u : E => (a : F) * Algebra.norm F u) ⁻¹' S) = κ * haarIntegers F S) → ForEF fun F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ χ σ η => ∀ (a : Fˣ), (¬ ∃ t : Eˣ, Algebra.norm F (t : E) = a) → ∀ N₀ : ℤ,
  ∃ n₁ ≤ N₀, ∃ n₂ ≤ N₀,
    (∫ u in (valBall E n₁ : Set E), (χ (Algebra.norm F u) : ℂ) ∂muE E χ) +
      ((modulus (a : F) : ℝ) : ℂ) * ∫ u in (valBall E n₂ : Set E), (χ ((a : F) * Algebra.norm F u) : ℂ) ∂muE E χ = 0 := by
  intro H F _ _ _ _ _ _ _ χ hχ hχ1 E _ _ _ _ _ _ _ hfr hcont σ hσ η hη a hna N₀
  haveI : Fact (Module.finrank F E = 2) := ⟨hfr⟩
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  haveI : ValuativeExtension F E := GlobalTheory.CompanionTheory.WeilSB.valuativeExtension_of_continuous hcont
  haveI : Algebra.IsSeparable F E := inferInstance
  have hnr : a ∉ (normUnits F E).range := fun ⟨t, ht⟩ => hna ⟨t, by rw [← coe_normUnits, ht]⟩
  obtain ⟨κ, -, hκ⟩ := H F E hcont a hnr
  obtain ⟨b, hχb⟩ := AddChar.ne_one_iff.1 hχ1
  obtain ⟨M, hM⟩ := exists_mem_valBall_neg_nat b
  obtain ⟨m, h0, h1, h2⟩ : ∃ m : ℤ, m ≤ -(M : ℤ) ∧ m ≤ ord (1 : F) + residueDegree F E * N₀ ∧
      m ≤ ord (a : F) + residueDegree F E * N₀ :=
    ⟨min (-(M : ℤ)) (min (ord (1 : F) + residueDegree F E * N₀)
      (ord (a : F) + residueDegree F E * N₀)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hbm : b ∈ valBall F m := valBall_antitone h0 hM
  exact ⟨radius F E 1 m, radius_le h1, radius F E (a : F) m, radius_le h2,
    ball_sum_eq_zero hcont hχ a.ne_zero _ κ hκ hbm hχb (muE E χ)⟩
end GlobalTheory.CompanionTheory.WeilGaussNon
