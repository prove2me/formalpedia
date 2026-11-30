-- Prove2me | solution 1 for GaussianSobolev.exists_smooth_compactSupport_seq_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:50:26.864618+00:00
-- url     : https://prove2.me/submissions/73962133-a386-4873-9be7-d983ae384207

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_f2.hex_47.Thm_GaussianSobolev_dense_smooth_compactSupport_W12Gaussian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (f : E n → ℝ)
    (hf : MemW12Gaussian n f (stdGaussianE n))
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    ∃ g : ℕ → (E n → ℝ),
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k)) ∧
      (∀ k, HasCompactSupport (g k)) ∧
      Tendsto (fun k => GaussianSobolevNormSq n (f - g k) (stdGaussianE n)) atTop (nhds 0) := by
  -- For each k, apply the density theorem with ε = 1/(k+1) > 0
  have heps : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  -- Use the density theorem to get existence for each k
  have hexists : ∀ k : ℕ, ∃ g : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      GaussianSobolevNormSq n (f - g) (stdGaussianE n) < ENNReal.ofReal (1 / (k + 1)) :=
    fun k => dense_smooth_compactSupport_W12Gaussian f hf hf_diff hf_grad_cont _ (heps k)
  -- Extract the sequence using choice
  choose g hg_smooth hg_supp hg_bound using hexists
  use g
  refine ⟨hg_smooth, hg_supp, ?_⟩
  -- Show convergence to 0
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- The sequence ENNReal.ofReal (1/(k+1)) → 0
  have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
    have h1 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    rw [← h1]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  -- Get N such that for k ≥ N, ENNReal.ofReal (1/(k+1)) ≤ ε
  rw [ENNReal.tendsto_nhds_zero] at htend
  obtain ⟨N, hN⟩ := (htend ε hε).exists_forall_of_atTop
  filter_upwards [Filter.Ici_mem_atTop (α := ℕ) N] with k hk
  exact le_of_lt (lt_of_lt_of_le (hg_bound k) (hN k hk))
end GaussianSobolev
