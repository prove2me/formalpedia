-- Prove2me | solution 1 for GlobalTheory.TransUnit.trU_laws
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:11:00.758925+00:00
-- url     : https://prove2.me/submissions/8b71fdd8-1f94-41b1-8c7b-14789d13e6f4

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBound
import Definitions.hex_4e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SurjectiveAppTopIntegralModelSquare
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowerSeriesLimitOfCompatibleJetPointsStatement
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SpecPowerSeriesHomExtOfJetsStatement
import Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantSectionEqLimitChartPointStatement
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSymmetricLiftOddOrderLocalRingStatement
import Definitions.hex_b5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricLiftOrderSymmetryMultiplicativityStatement
import Definitions.hex_56.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermSymmetricTranslateFibreEqModelStatement
import Definitions.hex_df.hex_34.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartialsStatement
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalIotaSeriesEqQuadraticInversionPartialsStatement
import Definitions.hex_ac.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTranslateUnitSymmetricFormalGroupPoint
import Theorems.hex_1f.hex_85.Thm_GlobalTheory_TransUnit_quadN_of_diff
import Theorems.hex_2e.hex_0d.Thm_GlobalTheory_TransUnit_quadQ_of_diff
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
open GlobalTheory GlobalTheory.TransUnit
variable {Γ Γ' U : Type*} [CommGroup Γ] [CommGroup Γ'] [CommGroup U]
theorem solution {θ p₁ p₂ : Γ → Γ → Γ → U} {ρ φ : Γ → U} {e : Γ → Γ → U} (w : Γ →* Γ) {a : Γ} {k : ℕ}
    (h : LiftLaws θ ρ φ w a k) (ha : a ^ k = 1)
    (h₁ : ∀ x y z, θ x y z = p₁ x y z * (e (x * y) z / (e x z * e y z)))
    (h₂ : ∀ x y z, θ x y z = p₂ x y z * (e x (y * z) / (e x y * e x z)))
    (e₁ : ∀ z, e 1 z = 1) (e₂ : ∀ x, e x 1 = 1) :
    (∀ x y, trU ρ φ e w a k (x * y) * trU ρ φ e w a k 1 =
      trU ρ φ e w a k x * trU ρ φ e w a k y * (quadQ p₁ p₂ w x y a)⁻¹ ^ k) ∧
    (∀ x, ∏ j ∈ Finset.range k, trU ρ φ e w a k (a ^ j * x) = 1) ∧
    trU ρ φ e w a k 1 * quadN p₁ p₂ w a ^ k * trU ρ φ e w a k a⁻¹ = 1 := by
  obtain ⟨o, s, m⟩ := h
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · have := congrArg Additive.ofMul (m x y)
    rw [quadQ_of_diff w h₁ h₂] at this
    apply Additive.ofMul.injective
    simp only [trU, c3, _root_.mul_one, _root_.one_mul, e₁, mul_comm a, ofMul_mul, ofMul_div, ofMul_pow, ofMul_inv, ofMul_one] at this ⊢
    linear_combination (norm := module) this
  · simp only [trU]
    rw [Finset.prod_mul_distrib, o, _root_.one_mul, Finset.prod_pow]
    have := Finset.prod_range_div (fun j => ρ (a ^ j * x) * e (a ^ j * x) (w (a ^ j * x))) k
    simp only [pow_succ', _root_.mul_assoc] at this
    rw [this, ha, pow_zero, div_self', one_pow]
  · have := congrArg Additive.ofMul s
    rw [quadN_of_diff w h₁ h₂ e₁ e₂] at this
    apply Additive.ofMul.injective
    simp only [trU, _root_.mul_one, mul_inv_cancel, ofMul_mul, ofMul_div, ofMul_pow, ofMul_one] at this ⊢
    linear_combination (norm := module) this
