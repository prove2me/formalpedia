-- Prove2me | solution 1 for GlobalTheory.WeightApprox.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:19.166507+00:00
-- url     : https://prove2.me/submissions/a1116c81-26bc-4de6-b9b5-02b645c78522

import Mathlib
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_c6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoIntegralWeightsApproxReal
import Theorems.hex_bb.hex_b1.Thm_GlobalTheory_WeightApprox_linRoot_smul
import Theorems.hex_ee.hex_a7.Thm_GlobalTheory_WeightApprox_continuous_comp_of_filtered_continuity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula Filter Topology
open GlobalTheory GlobalTheory.WeightApprox
namespace GlobalTheory.WeightApprox
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ) (Φ : Pol ι N →ₗ[ℝ] ℝ) (d : ℕ) (lam : ι → Fin N → ℝ), ∃ (u : ℕ → ι → Fin N → ℤ) (c : ℕ → ℝ), (∀ m, 0 < c m) ∧ (∀ m τ (a b : Fin N), lam τ a ≤ lam τ b → u m τ a ≤ u m τ b) ∧ Tendsto (fun m => c m * Φ (linRoot (fun τ i => (u m τ i : ℝ)) ^ d)) atTop (𝓝 (Φ (linRoot lam ^ d))) := by
  intro ι _ N Φ d lam
  refine ⟨fun m τ i => ⌊((m : ℝ) + 1) * lam τ i⌋, fun m => 1 / ((m : ℝ) + 1) ^ d, ?_, ?_, ?_⟩
  · intro m; positivity
  · intro m τ a b h
    exact Int.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))
  · have hcont : Continuous (fun w : ι → Fin N → ℝ => Φ (linRoot w ^ d)) := by
      simpa using continuous_comp_of_filtered_continuity Φ d 1
    set v : ℕ → ι → Fin N → ℝ := fun m τ i => 1 / ((m : ℝ) + 1) * (⌊((m : ℝ) + 1) * lam τ i⌋ : ℝ)
      with hv
    have heq : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ^ d *
        Φ (linRoot (fun τ i => ((⌊((m : ℝ) + 1) * lam τ i⌋ : ℤ) : ℝ)) ^ d) = Φ (linRoot (v m) ^ d) := by
      intro m
      rw [hv]
      simp only
      rw [linRoot_smul, mul_pow, ← C_pow, C_mul', map_smul, smul_eq_mul, one_div_pow]
    simp_rw [heq]
    have hlim : Tendsto v atTop (𝓝 lam) := by
      rw [tendsto_pi_nhds]; intro τ
      rw [tendsto_pi_nhds]; intro i
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hlow : Tendsto (fun m : ℕ => lam τ i - 1 / ((m : ℝ) + 1)) atTop (𝓝 (lam τ i)) := by
        have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℕ => lam τ i) atTop (𝓝 (lam τ i))).sub h0
        simpa using h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
      · intro m
        have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h1 := Int.sub_one_lt_floor (((m : ℝ) + 1) * lam τ i)
        show lam τ i - 1 / ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) * (⌊((m : ℝ) + 1) * lam τ i⌋ : ℝ)
        rw [one_div_mul_eq_div, le_div_iff₀ hp, sub_mul, one_div_mul_cancel hp.ne']
        linarith
      · intro m
        have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h1 := Int.floor_le (((m : ℝ) + 1) * lam τ i)
        show 1 / ((m : ℝ) + 1) * (⌊((m : ℝ) + 1) * lam τ i⌋ : ℝ) ≤ lam τ i
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hp]
        linarith
    exact (hcont.tendsto lam).comp hlim
end GlobalTheory.WeightApprox
