-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.theorem_5_5_equilibrium_condition
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:28:20.348543+00:00
-- url     : https://prove2.me/submissions/b94927ab-7197-42eb-8784-0e291596592d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_60.hex_fe.Def_SmoothAmbEq_Gaussian_Equilibrium
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Theorems.hex_ce.hex_45.Thm_SmoothAmbEq_Gaussian_lemma_C_2
import Theorems.hex_37.hex_c3.Thm_SmoothAmbEq_Gaussian_value_pi_star
import Theorems.hex_3d.hex_cc.Thm_SmoothAmbEq_Gaussian_theorem_5_5_spike_inequality

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace EqCond

open SmoothAmbEq.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω]

lemma zeta_pos (M : Model) {s : ℝ} (hs : 0 ≤ s) : 0 < M.ζ s := by
  have h1 := M.hσ
  have h2 := M.hσ₀
  have : 0 < M.σ ^ 2 + s * M.σ₀ ^ 2 :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hs (sq_nonneg _))
  unfold Model.ζ
  positivity

/-- Gaussian integrability of `exp(a z² + b z)` when `2 a v < 1`. -/
lemma integrable_exp_quad (μ a b : ℝ) (v : ℝ≥0) (h : 2 * a * v < 1) :
    Integrable (fun z => Real.exp (a * z ^ 2 + b * z)) (gaussianReal μ v) := by
  have h1 := ((lemma_C_2 μ a b v).1 h).1
  refine (lintegral_ofReal_ne_top_iff_integrable (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z => (Real.exp_pos _).le)).1 ?_
  rw [h1]; exact ENNReal.ofReal_ne_top

lemma integrable_quad (μ c₀ c₁ c₂ : ℝ) (v : ℝ≥0) :
    Integrable (fun z => c₀ + c₁ * z + c₂ * z ^ 2) (gaussianReal μ v) := by
  have h1 : Integrable (fun z : ℝ => z) (gaussianReal μ v) := by
    have := (memLp_id_gaussianReal (μ := μ) (v := v) 1)
    exact memLp_one_iff_integrable.1 (by exact_mod_cast this)
  have h2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal μ v) :=
    (memLp_id_gaussianReal (μ := μ) (v := v) 2).integrable_sq
  exact ((integrable_const c₀).add (h1.const_mul c₁)).add (h2.const_mul c₂)

lemma finite_J_star (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t x β : ℝ)
    (ht : t ∈ Icc 0 M.T) : HasFiniteJ M P W (piStar M c) t x β := by
  refine ⟨fun z => (value_pi_star M c hc P W hW z t x β ht).1, ?_⟩
  have hv : (fun z => M.φ (insideValue M P W (piStar M c) z t x β)) =
      fun z => M.φ (gz M c z t x β) := by
    funext z; rw [(value_pi_star M c hc P W hW z t x β ht).2]
  rw [hv]
  have hk := M.hk
  set E := Real.exp (M.r * (M.T - t))
  -- `-g^z = (1/k) exp(L z)` with `L` quadratic in `z`
  have hneg : ∀ z, -gz M c z t x β = (1 / M.k) * Real.exp (-M.k * E * x + fz c z t β) := by
    intro z; simp [gz, E]
  have hz := zeta_pos M ht.1
  unfold SmoothAmbEq.Gaussian.posterior
  have hv' : ((M.ζ t).toNNReal : ℝ) = M.ζ t := Real.coe_toNNReal _ hz.le
  by_cases hα : M.α = 0
  · have e : (fun z => M.φ (gz M c z t x β)) = fun z =>
        (Real.log M.k + M.k * E * x - (1 / 2 * c.m₁ t * β ^ 2 + c.m₄ t * β + c.m₆ t))
          + (-(c.m₂ t * β) - c.m₅ t) * z + (-(1 / 2 * c.m₃ t)) * z ^ 2 := by
      funext z
      simp only [Model.φ, hα, if_true, hneg, fz]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
      ring
    rw [e]; exact integrable_quad _ _ _ _ _
  · have e : (fun z => M.φ (gz M c z t x β)) = fun z =>
        (-(1 / M.α) * (1 / M.k) ^ M.α * Real.exp (M.α * (-M.k * E * x
          + 1 / 2 * c.m₁ t * β ^ 2 + c.m₄ t * β + c.m₆ t))) *
          Real.exp (M.α * (1 / 2 * c.m₃ t) * z ^ 2 + M.α * (c.m₂ t * β + c.m₅ t) * z) := by
      funext z
      simp only [Model.φ, hα, if_false, hneg]
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
        mul_assoc, ← Real.exp_add]
      simp only [fz]
      ring_nf
    rw [e]
    refine Integrable.const_mul (integrable_exp_quad _ _ _ _ ?_) _
    rw [hv']
    have hD := hc.1 t ht
    have h1 : M.α * c.m₃ t * M.ζ t < 1 := by
      have := mul_lt_mul_of_pos_right hD hz
      rw [sub_mul, inv_mul_cancel₀ hz.ne'] at this
      linarith
    linarith

end EqCond

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) :
    ∀ t ∈ Ico 0 M.T, ∀ x β : ℝ,
      HasFiniteJ M P W (piStar M c) t x β ∧
      ∀ π : Strategy, Admissible M P W π →
        (∀ᶠ h in 𝓝[>] (0 : ℝ), Admissible M P W (spike π (piStar M c) t h)) →
        (∀ᶠ h in 𝓝[>] (0 : ℝ), HasFiniteJ M P W (spike π (piStar M c) t h) t x β) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
          (J M P W (spike π (piStar M c) t h) t x β - J M P W (piStar M c) t x β) / h ≤ ε := by
  intro t ht x β
  exact ⟨EqCond.finite_J_star M c hc P W hW t x β ⟨ht.1, ht.2.le⟩,
    theorem_5_5_spike_inequality M a ha hα c hc P W hW t ht x β⟩
