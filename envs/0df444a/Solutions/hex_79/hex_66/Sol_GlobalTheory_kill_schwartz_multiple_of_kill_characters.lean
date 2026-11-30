-- Prove2me | solution 1 for GlobalTheory.kill_schwartz_multiple_of_kill_characters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:04:05.159509+00:00
-- url     : https://prove2.me/submissions/654fe603-2361-48b3-b8f4-78035def370e

import Mathlib
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_23.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierModulatedSchwartzBoundsStatement
import Definitions.hex_43.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSuperpositionStatement
import Definitions.hex_c9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWeightedIntegralStatement
import Definitions.hex_d2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommuteStatement
import Definitions.hex_8f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalVanishMul
import Theorems.hex_39.hex_0e.Thm_GlobalTheory_schwartz_functional_integral_exchange
import Theorems.hex_f6.hex_49.Thm_GlobalTheory_T_fourier_modulated_schwartz_bounds
import Theorems.hex_27.hex_ab.Thm_GlobalTheory_T_schwartz_fourier_superposition
import Theorems.hex_31.hex_bc.Thm_GlobalTheory_schwartz_continuousAt_of_pointwise_of_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (T : SchwartzMap V ℂ →L[ℂ] ℂ)
    (g : SchwartzMap V ℂ), (∀ (ξ : V →L[ℝ] ℝ) (h : SchwartzMap V ℂ), (∀ x, h x = Complex.exp ((ξ x : ℂ) * Complex.I) * g x) → T h = 0) →
    ∀ (ψ h : SchwartzMap V ℂ), (∀ x, h x = g x * ψ x) → T h = 0 := by
  intro V _ _ _ T g hT ψ h hh
  obtain ⟨H, hH, hHb⟩ := GlobalTheory.T.fourier_modulated_schwartz_bounds g
  obtain ⟨m, A, φ, hφc, hφi, hψ⟩ := GlobalTheory.T.schwartz_fourier_superposition ψ
  set Φ : EuclideanSpace ℝ (Fin m) → SchwartzMap V ℂ := fun w => H (A w) with hΦ
  have hb : ∀ k n : ℕ, ∃ C : ℝ, ∀ w x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Φ w) x‖ ≤ C * (1 + ‖w‖) ^ n := by
    intro k n
    obtain ⟨C, hC⟩ := hHb k n
    refine ⟨|C| * (1 + ‖A‖) ^ n, fun w x => (hC (A w) x).trans ?_⟩
    have h1 : 1 + ‖A w‖ ≤ (1 + ‖A‖) * (1 + ‖w‖) := by
      nlinarith [A.le_opNorm w, norm_nonneg A, norm_nonneg w]
    calc C * (1 + ‖A w‖) ^ n ≤ |C| * ((1 + ‖A‖) * (1 + ‖w‖)) ^ n :=
          mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) h1 n) (by positivity) (abs_nonneg C)
      _ = |C| * (1 + ‖A‖) ^ n * (1 + ‖w‖) ^ n := by rw [mul_pow]; ring
  have hcont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro w0
    refine schwartz_continuousAt_of_pointwise_of_bounded Φ w0 (fun v => ?_) (fun k n => ?_)
    · simp only [hΦ, hH]
      fun_prop
    · obtain ⟨C, hC⟩ := hb k n
      refine ⟨|C| * (2 + ‖w0‖) ^ n, ?_⟩
      filter_upwards [Metric.ball_mem_nhds w0 one_pos] with w hw v
      refine (hC w v).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ n) (by positivity) (abs_nonneg C))
      have h1 := mem_ball_iff_norm.1 hw
      have h2 := norm_sub_norm_le w w0
      linarith
  have hrep : ∀ x, h x = ∫ w, φ w * Φ w x := by
    intro x
    rw [hh, hψ, ← integral_const_mul]
    congr 1; funext w
    simp only [hΦ, hH]; ring
  rw [schwartz_functional_integral_exchange volume T Φ hcont hb φ hφc.aestronglyMeasurable hφi h hrep]
  have : ∀ w, T (Φ w) = 0 := fun w => hT (A w) (Φ w) (hH _)
  simp [this]
end GlobalTheory
