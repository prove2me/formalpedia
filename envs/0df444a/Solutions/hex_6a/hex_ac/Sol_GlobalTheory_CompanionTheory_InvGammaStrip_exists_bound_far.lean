-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InvGammaStrip.exists_bound_far
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:57:09.631602+00:00
-- url     : https://prove2.me/submissions/32390c06-2c0d-41e5-a991-80c482bdda47

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LGrowthGamma
import Definitions.hex_f1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DigammaBoundVerticalStrip
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInvGammaLeReflect
import Theorems.hex_d1.hex_47.Thm_GlobalTheory_CompanionTheory_InvGammaStrip_exists_bound_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Set
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvGammaStrip
namespace GlobalTheory.CompanionTheory.InvGammaStrip
theorem _root_.solution (a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| →
      ‖(Complex.Gamma z)⁻¹‖ ≤ K * Real.exp (π * |z.im|) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_left (min a (-1 / 2))
  refine ⟨K, hK0, ?_⟩
  have key : ∀ n : ℕ, ∀ z : ℂ, min a (-1 / 2) ≤ z.re → z.re ≤ 1 / 2 + n → 1 ≤ |z.im| →
      ‖(Complex.Gamma z)⁻¹‖ ≤ K * Real.exp (π * |z.im|) := by
    intro n
    induction n with
    | zero =>
      intro z h1 h2 h3
      refine hK z h1 (by simpa using h2) ?_
      intro h
      rw [h, abs_zero] at h3
      linarith
    | succ n ih =>
      intro z h1 h2 h3
      by_cases hz : z.re ≤ 1 / 2 + n
      · exact ih z h1 hz h3
      push_neg at hz
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hlow : min a (-1 / 2) ≤ (z - 1).re := by
        have : min a (-1 / 2) ≤ -1 / 2 := min_le_right _ _
        simp only [sub_re, one_re]
        linarith
      have hup : (z - 1).re ≤ 1 / 2 + n := by
        push_cast at h2
        simp only [sub_re, one_re]
        linarith
      have him : (z - 1).im = z.im := by simp
      have h := ih (z - 1) hlow hup (by rwa [him])
      rw [him] at h
      have hrec := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z - 1)
      rw [sub_add_cancel] at hrec
      have hnorm : 1 ≤ ‖z - 1‖ := h3.trans (by
        rw [← him]
        exact Complex.abs_im_le_norm _)
      have hle : ‖(Complex.Gamma z)⁻¹‖ ≤ ‖(Complex.Gamma (z - 1))⁻¹‖ := by
        rw [hrec, norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) hnorm
      exact hle.trans h
  intro z h1 h2 h3
  obtain ⟨n, hn⟩ := exists_nat_ge b
  exact key n z ((min_le_left _ _).trans h1) (by linarith) h3
end GlobalTheory.CompanionTheory.InvGammaStrip
