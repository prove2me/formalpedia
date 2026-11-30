-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:15:17.244274+00:00
-- url     : https://prove2.me/submissions/3b5bb90a-92fc-4137-8fdb-9350b6c31f30

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_60.hex_e2.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_eq
import Theorems.hex_06.hex_c8.Thm_P2M_PositivityTheory_Rg_Sw_FFTSteps_CA_sq_nonneg__4cabea764ab7
import Theorems.hex_f4.hex_28.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_coord_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (P : PX m n) : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x, ‖evX P x‖ ≤ C * Real.exp (ε * sq x) := by
  induction P using MvPolynomial.induction_on
  next c =>
    intro ε hε
    refine ⟨‖c‖, fun x => ?_⟩
    have : 1 ≤ Real.exp (ε * sq x) := Real.one_le_exp (mul_nonneg hε.le (sq_nonneg' x))
    simp only [evX_eq, eval_C]
    nlinarith [norm_nonneg c]
  next p q hp hq =>
    intro ε hε
    obtain ⟨C1, h1⟩ := hp ε hε
    obtain ⟨C2, h2⟩ := hq ε hε
    refine ⟨C1 + C2, fun x => ?_⟩
    have : evX (p + q) x = evX p x + evX q x := by simp [evX_eq]
    rw [this]
    calc ‖evX p x + evX q x‖ ≤ ‖evX p x‖ + ‖evX q x‖ := norm_add_le _ _
      _ ≤ C1 * Real.exp (ε * sq x) + C2 * Real.exp (ε * sq x) := add_le_add (h1 x) (h2 x)
      _ = (C1 + C2) * Real.exp (ε * sq x) := by ring
  next p k hp =>
    intro ε hε
    obtain ⟨C1, h1⟩ := hp (ε / 2) (by linarith)
    refine ⟨max C1 0 * (1 + 1 / (ε / 2)), fun x => ?_⟩
    have e : evX (p * X k) x = evX p x * pt x k := by simp [evX_eq]
    have hk : ‖pt x k‖ ≤ (1 + 1 / (ε / 2)) * Real.exp (ε / 2 * sq x) := by
      rcases k with ⟨a, i, _ | _⟩
      · have hb := coord_bound (δ := ε / 2) (by linarith) x a i
        simp only [pt, Bool.false_eq_true, if_false]
        exact hb
      · have hb := coord_bound (δ := ε / 2) (by linarith) x a i
        simp only [pt, if_true, norm_star]
        exact hb
    have hp' : ‖evX p x‖ ≤ max C1 0 * Real.exp (ε / 2 * sq x) :=
      (h1 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    rw [e, norm_mul]
    calc ‖evX p x‖ * ‖pt x k‖ ≤ (max C1 0 * Real.exp (ε / 2 * sq x)) * ((1 + 1 / (ε / 2)) * Real.exp (ε / 2 * sq x)) :=
          mul_le_mul hp' hk (norm_nonneg _) (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
      _ = max C1 0 * (1 + 1 / (ε / 2)) * Real.exp (ε * sq x) := by
          rw [show ε * sq x = ε / 2 * sq x + ε / 2 * sq x by ring, Real.exp_add]; ring
end PositivityTheory.Rg.Sw.FFTSteps.CA
