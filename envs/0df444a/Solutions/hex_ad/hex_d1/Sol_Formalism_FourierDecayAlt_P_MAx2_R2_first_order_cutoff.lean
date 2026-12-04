-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.first_order_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:49:16.023324+00:00
-- url     : https://prove2.me/submissions/79c8c4fc-87e2-4e7d-9d1d-53fcd64cf684

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_21.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_th_gg
import Theorems.hex_d2.hex_a0.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_thb_gg
import Theorems.hex_3e.hex_9a.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_fd_phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution (hτ : 1 ≤ τ) {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ) {ε : ℝ} (hε : 0 < ε) (h0 : ∀ x, x ≤ ε → φ x = 0)
    (hb : ∀ p, ∃ C, ∀ x, 0 < x → |LE.ld p φ x| ≤ C) : T1 0 (phiS (τ := τ) hφ) := by
  obtain ⟨C0, hC0⟩ := hb 0
  obtain ⟨C1, hC1⟩ := hb 1
  have n0 : 0 ≤ C0 := (abs_nonneg _).trans (hC0 1 one_pos)
  have n1 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 1 one_pos)
  have key : ∀ q : Qp 0 τ, ‖((LE.ld 1 φ (Gf τ q.1) / Gf τ q.1 : ℝ) : ℂ) * (q.1.2 * conj q.1.2)‖ ≤
      C1 * (1 + τ / ε) * ‖q.1.2‖ ^ (0 : ℤ) := fun q => by
    have hp := Gf_pos q
    rw [zpow_zero, mul_one, Complex.mul_conj, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    have hn : Complex.normSq q.1.2 = Gf τ q.1 + τ := by simp [Gf]
    by_cases hlt : Gf τ q.1 < ε
    · have : LE.ld 1 φ (Gf τ q.1) = 0 := by
        rw [LE.ld, iteratedDeriv_one]
        have : (fun u => φ (Real.exp u)) =ᶠ[nhds (Real.log (Gf τ q.1))] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (Real.log_lt_log hp hlt)] with u hu
          exact h0 _ (le_of_lt ((Real.lt_log_iff_exp_lt hε).1 hu))
        rw [this.deriv_eq]; simp
      rw [this]; simp; positivity
    · push Not at hlt
      rw [hn, abs_mul, abs_div, abs_of_pos hp, abs_of_pos (by linarith : 0 < Gf τ q.1 + τ)]
      have h1 : τ / Gf τ q.1 ≤ τ / ε := div_le_div_of_nonneg_left (by linarith) hε hlt
      calc |LE.ld 1 φ (Gf τ q.1)| / Gf τ q.1 * (Gf τ q.1 + τ) = |LE.ld 1 φ (Gf τ q.1)| * (1 + τ / Gf τ q.1) := by
            field_simp
        _ ≤ C1 * (1 + τ / ε) := mul_le_mul (hC1 _ hp) (by linarith) (by positivity) n1
  refine ⟨⟨C0, n0, fun q => ?_⟩, ⟨C1 * (1 + τ / ε), by positivity, fun q => ?_⟩,
    ⟨C1 * (1 + τ / ε), by positivity, fun q => ?_⟩⟩
  · have := hC0 _ (Gf_pos q)
    rw [LE.ld, iteratedDeriv_zero, Real.exp_log (Gf_pos q)] at this
    simpa [phiS, ev] using this
  · have e := congrArg (fun f => ev f q) (th_gg (τ := τ) hτ)
    simp only [ev_th, ev_mul, eval_zeta, ev_zb, wirt_alt] at e
    rw [ev_th, wirt_alt, fd_phi, fd_phi]
    convert key q using 2
    rw [← e]; ring
  · have e := congrArg (fun f => ev f q) (thb_gg (τ := τ) hτ)
    simp only [ev_thb, ev_mul, eval_zeta, ev_zb, wirt_zb] at e
    rw [ev_thb, wirt_zb, fd_phi, fd_phi]
    convert key q using 2
    rw [← e]; ring
end Formalism.FourierDecayAlt.P.MAx2.R2
