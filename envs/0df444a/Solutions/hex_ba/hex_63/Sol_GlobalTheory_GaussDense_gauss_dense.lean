-- Prove2me | solution 1 for GlobalTheory.GaussDense.gauss_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:46:38.830822+00:00
-- url     : https://prove2.me/submissions/17125fac-dc63-4fb2-9263-849b46f8948e

import Mathlib
import Definitions.hex_df.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveQuadraticLowerBoundStatement
import Definitions.hex_45.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialMultipleInSubmoduleStatement
import Definitions.hex_a7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialDensityStatement
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseCompactSupportSchwartzStatement
import Definitions.hex_47.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseAnalyticGrowthSchwartzStatement
import Definitions.hex_4e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseSchwartzMultipleNonvanishingStatement
import Definitions.hex_d2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialMultiplesDense
import Theorems.hex_6b.hex_f1.Thm_GlobalTheory_T_dense_analytic_growth_schwartz
import Theorems.hex_44.hex_e6.Thm_GlobalTheory_T_dense_compact_support_schwartz
import Theorems.hex_ae.hex_28.Thm_GlobalTheory_T_dense_schwartz_multiple_nonvanishing
import Theorems.hex_85.hex_e3.Thm_GlobalTheory_T_gaussian_polynomial_density
import Theorems.hex_78.hex_e5.Thm_GlobalTheory_T_polynomial_multiple_in_submodule
import Theorems.hex_44.hex_8b.Thm_GlobalTheory_T_positive_quadratic_lower_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
open GlobalTheory GlobalTheory.GaussDense
namespace GlobalTheory.GaussDense
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ), (∀ x, x ≠ 0 → 0 < (Q x x).re) →
    ∀ g : SchwartzMap V ℂ, (∀ x, g x = Complex.exp (-(Q x x))) →
    ∀ N : Submodule ℂ (SchwartzMap V ℂ), g ∈ N →
    (∀ f ∈ N, ∀ ℓ : V →ₗ[ℝ] ℝ, ∃ f₁ ∈ N, ∀ x, f₁ x = (ℓ x : ℂ) * f x) →
    Dense (N : Set (SchwartzMap V ℂ)) := by
  intro V _ _ _ Q hQ g hg N hgN hmul
  obtain ⟨c, hc, hcQ⟩ := GlobalTheory.T.positive_quadratic_lower_bound V Q hQ
  have hpoly := GlobalTheory.T.polynomial_multiple_in_submodule V N g hgN hmul
  have hgt : (⇑g).HasTemperateGrowth := g.hasTemperateGrowth
  let L : SchwartzMap V ℂ →L[ℂ] SchwartzMap V ℂ := SchwartzMap.smulLeftCLM ℂ (⇑g)
  have hL : ∀ ψ x, L ψ x = g x * ψ x := fun ψ x => by
    simp only [L, SchwartzMap.smulLeftCLM_apply_apply hgt, smul_eq_mul]
  have hclosed : IsClosed (L ⁻¹' (N.topologicalClosure : Set (SchwartzMap V ℂ))) :=
    N.isClosed_topologicalClosure.preimage L.continuous
  have hsub : {ψ : SchwartzMap V ℂ | ∃ A ρ : ℝ, ∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j} ⊆
      L ⁻¹' (N.topologicalClosure : Set (SchwartzMap V ℂ)) := by
    rintro ψ ⟨A, ρ, hb⟩
    exact GlobalTheory.T.gaussian_polynomial_density V Q c hc hcQ g hg N hpoly ψ A ρ hb (L ψ) (fun x => by rw [hL, mul_comm])
  have hall : ∀ ψ, L ψ ∈ N.topologicalClosure := by
    intro ψ
    have h1 := closure_minimal hsub hclosed
    rw [(GlobalTheory.T.dense_analytic_growth_schwartz GlobalTheory.T.dense_compact_support_schwartz V).closure_eq] at h1
    exact h1 (Set.mem_univ ψ)
  have hE : {F : SchwartzMap V ℂ | ∃ ψ : SchwartzMap V ℂ, ∀ x, F x = ψ x * g x} ⊆
      (N.topologicalClosure : Set (SchwartzMap V ℂ)) := by
    rintro F ⟨ψ, hψ⟩
    have : F = L ψ := by ext x; rw [hψ, hL, mul_comm]
    rw [this]; exact hall ψ
  have hD := (GlobalTheory.T.dense_schwartz_multiple_nonvanishing V g (fun x => by rw [hg]; exact Complex.exp_ne_zero _) (GlobalTheory.T.dense_compact_support_schwartz V)).mono hE
  rw [Submodule.topologicalClosure_coe] at hD
  exact hD.of_closure
end GlobalTheory.GaussDense
