-- Prove2me | solution 1 for SeveralComplexVariables.hasSum_torusIntegral_of_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:13.34651+00:00
-- url     : https://prove2.me/submissions/4285e649-9bd7-47ad-8458-c10d74c77dae

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {d : ℕ} {κ : Type*} [Countable κ]
    {F : κ → (Fin d → ℂ) → E}
    {g : (Fin d → ℂ) → E} {c : Fin d → ℂ} {R : Fin d → ℝ} {a : κ → ℝ}
    (ha : Summable a)
    (hFint : ∀ n, TorusIntegrable (F n) c R)
    (hbound : ∀ n θ, ‖F n (torusMap c R θ)‖ ≤ a n)
    (hsum : ∀ θ, HasSum (fun n => F n (torusMap c R θ)) (g (torusMap c R θ))) :
    HasSum (fun n => torusIntegral (F n) c R) (torusIntegral g c R) := by
  let J : (Fin d → ℝ) → ℂ := fun θ => ∏ i, R i * exp (θ i * I) * I
  have h := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Icc (0 : Fin d → ℝ) fun _ => 2 * π))
    (F := fun n θ => J θ • F n (torusMap c R θ))
    (f := fun θ => J θ • g (torusMap c R θ))
    (fun n _ => (∏ i, |R i|) * a n)
    (fun n => (hFint n).function_integrable.1)
    (fun n => ae_of_all _ fun θ => by
      rw [norm_smul]
      have hJ : ‖J θ‖ = ∏ i, |R i| := by simp [J]
      rw [hJ]
      exact mul_le_mul_of_nonneg_left (hbound n θ) (by positivity))
    (ae_of_all _ fun _ => (ha.mul_left (∏ i, |R i|)))
    (by
      simp only [tsum_mul_left]
      exact integrableOn_const (hs := measure_Icc_lt_top.ne))
    (ae_of_all _ fun θ => (hsum θ).const_smul (J θ))
  simpa [torusIntegral, J] using h
end SeveralComplexVariables
