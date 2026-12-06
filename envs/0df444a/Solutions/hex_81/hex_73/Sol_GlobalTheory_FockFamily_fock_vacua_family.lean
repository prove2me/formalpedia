-- Prove2me | solution 1 for GlobalTheory.FockFamily.fock_vacua_family
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:16:21.070045+00:00
-- url     : https://prove2.me/submissions/ebfd25e9-e7e2-4154-88c3-d6c8ffcc6ea5

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_05.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtDiagSumProdPairingStatement
import Definitions.hex_9b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitUpperRightBlockOfHeisenbergDerivativeSolutStatement
import Definitions.hex_5d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqExpFockGaussianFormOfHeisenbergDerivativeEqStatement
import Definitions.hex_48.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffProdLinearMapUpperRightLowerRightBlocksStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffFockGaussianFormOfLinearMapFamilyStatement
import Definitions.hex_34.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzGaussianFormReNegStatement
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UniformlyNegDefiniteNearOfContinuousQuadFormFamiStatement
import Definitions.hex_ab.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaSmoothFamilyComplexGaussians
import Theorems.hex_5f.hex_d8.Thm_GlobalTheory_T_contDiff_fockGaussianFormOfLinearMap_family
import Theorems.hex_0a.hex_15.Thm_GlobalTheory_T_contDiff_prodLinearMap_upperRight_lowerRight_blocks
import Theorems.hex_4c.hex_9d.Thm_GlobalTheory_T_eq_exp_fockGaussianForm_of_heisenbergDerivative_eq
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_T_exists_hasDerivAt_diag_eq_sum_mul_pairings
import Theorems.hex_92.hex_9b.Thm_GlobalTheory_T_gaussian_form_re_neg_of_ne_zero
import Theorems.hex_03.hex_ac.Thm_GlobalTheory_T_isUnit_upperRightBlock_of_heisenbergDerivative_solution
import Theorems.hex_b4.hex_d6.Thm_GlobalTheory_T_uniformly_negDefinite_near_of_continuous_quadForm_family
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.FockFamily
theorem solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), (∀ q, (∀ x, β x q = 0) → q = 0) →
    ∀ J : ℝ → (V × V) →ₗ[ℝ] (V × V), (∀ w, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => J t w) → (∀ t w, J t (J t w) = -w) →
    (∀ t, ∃ g : SchwartzMap V ℂ, g ≠ 0 ∧ ∀ w x, GlobalTheory.GaussLine.dHeis β (J t w) ⇑g x = Complex.I * GlobalTheory.GaussLine.dHeis β w ⇑g x) →
    ∃ M : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℂ, (∀ x y, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => M t x y) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × V => M p.1 p.2 p.2) ∧
      (∀ t₀ : ℝ, ∃ ε > 0, ∀ᶠ t in nhds t₀, ∀ x, (M t x x).re ≤ -(ε * ‖x‖ ^ 2)) ∧
      (∀ t (g : SchwartzMap V ℂ), (∀ w x, GlobalTheory.GaussLine.dHeis β (J t w) ⇑g x = Complex.I * GlobalTheory.GaussLine.dHeis β w ⇑g x) →
        ∀ x, g x = g 0 * Complex.exp (M t x x)) ∧
      ∃ (n : ℕ) (qs qs' : Fin n → V) (cs : Fin n → ℂ), ∀ x,
        HasDerivAt (fun t => M t x x) (∑ i, cs i * (β x (qs i) : ℂ) * (β x (qs' i) : ℂ)) 0 := by
  intro V _ _ _ β hβ J hJ _ hex
  choose g0 hg0ne hg0 using hex
  have hunit : ∀ t, IsUnit (GlobalTheory.FockFamily.blockB (J t)) := fun t =>
    GlobalTheory.T.isUnit_upperRightBlock_of_heisenbergDerivative_solution β hβ (J t) (g0 t) (g0 t).continuous (fun h => hg0ne t (SchwartzMap.ext (fun x => congrFun h x))) (hg0 t)
  obtain ⟨hB, hD⟩ := GlobalTheory.T.contDiff_prodLinearMap_upperRight_lowerRight_blocks J hJ
  obtain ⟨hsm, hjoint⟩ := GlobalTheory.T.contDiff_fockGaussianFormOfLinearMap_family β J hB hD hunit
  have hray : ∀ t (g : SchwartzMap V ℂ), (∀ w x, GlobalTheory.GaussLine.dHeis β (J t w) ⇑g x =
      Complex.I * GlobalTheory.GaussLine.dHeis β w ⇑g x) → ∀ x, g x = g 0 * Complex.exp (GlobalTheory.FockFamily.fockForm β (J t) x x) :=
    fun t g hg => GlobalTheory.T.eq_exp_fockGaussianForm_of_heisenbergDerivative_eq β (J t) (hunit t) g g.differentiable hg
  refine ⟨fun t => GlobalTheory.FockFamily.fockForm β (J t), hsm, hjoint, ?_, hray, ?_⟩
  · exact GlobalTheory.T.uniformly_negDefinite_near_of_continuous_quadForm_family (fun t => GlobalTheory.FockFamily.fockForm β (J t)) hjoint.continuous
      (fun t v hv => GlobalTheory.T.gaussian_form_re_neg_of_ne_zero _ (g0 t) (hg0ne t) (hray t (g0 t) (hg0 t)) v hv)
  · exact GlobalTheory.T.exists_hasDerivAt_diag_eq_sum_mul_pairings β hβ _ (fun x y => ((hsm x y).differentiable (by simp)).differentiableAt)
