-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementH.denom_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:36:09.271043+00:00
-- url     : https://prove2.me/submissions/6483cbf6-0ad5-47a3-9114-3912567844e6

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
import Definitions.hex_56.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegersBoundedEmbeddingsCountStatement
import Definitions.hex_e9.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorBoundByHeightStatement
import Definitions.hex_01.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticIntegralCoefficientsBoundStatement
import Definitions.hex_c6.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableHeightPowOfPolynomialCountStatement
import Definitions.hex_9e.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftInvertibleExistsNonzeroMinorStatement
import Definitions.hex_51.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PluckerMinorsDetermineColumnSpaceStatement
import Definitions.hex_de.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceMinorHeightBoundStatement
import Definitions.hex_40.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMinorHeightBoundStatement
import Definitions.hex_ac.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactEntriesIntegralStatement
import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormFinitePlaceBoundStatement
import Definitions.hex_9f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormInfinitePlaceBoundStatement
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
import Theorems.hex_d8.hex_ad.Thm_GlobalTheory_CompanionTheory_GodementH_finite_mulSupport_locFin
import Theorems.hex_3a.hex_bb.Thm_GlobalTheory_CompanionTheory_GodementH_isIntegral_of_quad
import Theorems.hex_6c.hex_0f.Thm_GlobalTheory_CompanionTheory_GodementH_le_supBar
import Theorems.hex_ca.hex_d0.Thm_GlobalTheory_CompanionTheory_GodementH_one_le_locFin
import Theorems.hex_eb.hex_e4.Thm_GlobalTheory_CompanionTheory_GodementH_one_le_supBar
import Theorems.hex_ac.hex_f5.Thm_GlobalTheory_T_denominator_bound_by_height
import Theorems.hex_3a.hex_79.Thm_GlobalTheory_T_quadratic_integral_coefficients_bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementH
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {J : Type} [Fintype J]
theorem solution (hcm : IsCMExt F E σ) {u : J → E} {f₀ : J} (hu : u f₀ = 1) (f : J) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ≥0) ≤ (∏ᶠ v, locFin σ v u) ^ 2 ∧ IsIntegral ℤ ((m : E) * u f) := by
  obtain ⟨y₁, y₂, hq, hy⟩ := GlobalTheory.T.quadratic_integral_coefficients_bound F E σ hcm (u f)
  have hloc : ∀ (v : Pl F), max 1 ‖algebraMap F (Fv F v) y₁‖₊ ≤ locFin σ v u ∧ max 1 ‖algebraMap F (Fv F v) y₂‖₊ ≤ locFin σ v u := by
    intro v
    obtain ⟨h1, h2⟩ := hy v (embBar F E v)
    have a1 := le_supBar v (embBar F E v) u f
    have b1 := le_supBar v ((embBar F E v).comp σ) u f
    have a2 : 1 ≤ supBar v (embBar F E v) u := one_le_supBar v _ hu
    have b2 : 1 ≤ supBar v ((embBar F E v).comp σ) u := one_le_supBar v _ hu
    have hl : locFin σ v u = supBar v (embBar F E v) u * supBar v ((embBar F E v).comp σ) u := rfl
    have hb1 : absBar F v (embBar F E v (σ (u f))) ≤ supBar v ((embBar F E v).comp σ) u := b1
    refine ⟨max_le (one_le_locFin v hu) ?_, max_le (one_le_locFin v hu) ?_⟩
    · refine h1.trans (max_le ?_ ?_)
      · rw [hl]; exact a1.trans (le_mul_of_one_le_right' b2)
      · rw [hl]; exact hb1.trans (le_mul_of_one_le_left' a2)
    · rw [h2, hl]; exact mul_le_mul' a1 hb1
  have hs := finite_mulSupport_locFin σ hu
  have hsup : ∀ y : F, (∀ v : Pl F, max 1 ‖algebraMap F (Fv F v) y‖₊ ≤ locFin σ v u) →
      ∏ᶠ v : Pl F, max 1 ‖algebraMap F (Fv F v) y‖₊ ≤ ∏ᶠ v, locFin σ v u := by
    intro y hy
    have hsub : (Function.mulSupport fun v : Pl F => max 1 ‖algebraMap F (Fv F v) y‖₊).Finite := by
      refine hs.subset fun v hv hv' => hv ?_
      exact le_antisymm ((hy v).trans (le_of_eq hv')) (le_max_left _ _)
    exact finprod_le_finprod' hsub hs hy
  obtain ⟨m₁, p₁, l₁, i₁⟩ := GlobalTheory.T.denominator_bound_by_height F y₁
  obtain ⟨m₂, p₂, l₂, i₂⟩ := GlobalTheory.T.denominator_bound_by_height F y₂
  refine ⟨m₁ * m₂, Nat.mul_pos p₁ p₂, ?_, ?_⟩
  · rw [sq]; push_cast
    exact mul_le_mul' (l₁.trans (hsup _ fun v => (hloc v).1)) (l₂.trans (hsup _ fun v => (hloc v).2))
  · have j₁ : IsIntegral ℤ ((m₁ : E) * algebraMap F E y₁) := by
      have := i₁.map (IsScalarTower.toAlgHom ℤ F E)
      simpa using this
    have j₂ : IsIntegral ℤ ((m₂ : E) * algebraMap F E y₂) := by
      have := i₂.map (IsScalarTower.toAlgHom ℤ F E)
      simpa using this
    have n₁ : IsIntegral ℤ (m₁ : E) := isIntegral_natCast _
    have n₂ : IsIntegral ℤ (m₂ : E) := isIntegral_natCast _
    refine isIntegral_of_quad (b := (m₂ : E) * ((m₁ : E) * algebraMap F E y₁))
      (c := (m₁ : E) ^ 2 * (m₂ : E) * ((m₂ : E) * algebraMap F E y₂)) (n₂.mul j₁) (((n₁.pow 2).mul n₂).mul j₂) ?_
    push_cast
    linear_combination ((m₁ : E) * m₂) ^ 2 * hq
