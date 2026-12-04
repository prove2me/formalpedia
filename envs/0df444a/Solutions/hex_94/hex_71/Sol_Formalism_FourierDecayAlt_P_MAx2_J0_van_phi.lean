-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.van_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:10:53.431579+00:00
-- url     : https://prove2.me/submissions/448933af-0b7a-4420-b136-6c4c06032a79

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_7e.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_GR_pos
import Theorems.hex_ee.hex_d7.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Gf_eq
import Theorems.hex_d1.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_phiS
import Theorems.hex_4a.hex_29.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_th_phi
import Theorems.hex_9f.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_thb_phi
import Theorems.hex_b7.hex_0c.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_log_derivative_vanish_near_zero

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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution (hτ : 0 ≤ τ) {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ) {ε : ℝ} (hε : 0 < ε) (h0 : ∀ x, x ≤ ε → φ x = 0)
    (hb : ∀ p, ∃ C, ∀ x, 0 < x → |LE.ld p φ x| ≤ C) :
    Van (ε / 2) (phiS (τ := τ) hφ) ∧ Van (ε / 2) (th (phiS (τ := τ) hφ)) ∧ Van (ε / 2) (thb (phiS (τ := τ) hφ)) := by
  obtain ⟨C0, hC0⟩ := hb 0
  obtain ⟨C1, hC1⟩ := hb 1
  have n1 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 1 one_pos)
  have key : ∀ q : Qp 0 τ, (GR q ≤ ε / 2 → ((LE.ld 1 φ (Gf τ q.1) / Gf τ q.1 : ℝ) : ℂ) * (q.1.2 * conj q.1.2) = 0) ∧
      ‖((LE.ld 1 φ (Gf τ q.1) / Gf τ q.1 : ℝ) : ℂ) * (q.1.2 * conj q.1.2)‖ ≤ C1 * (1 + τ / ε) := fun q => by
    have hp := Gf_pos q
    have hn : Complex.normSq q.1.2 = Gf τ q.1 + τ := by simp [Gf]
    refine ⟨fun hq => ?_, ?_⟩
    · rw [log_derivative_vanish_near_zero hε h0 hp (by rw [Gf_eq]; linarith)]; simp
    rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hlt : Gf τ q.1 < ε
    · rw [log_derivative_vanish_near_zero hε h0 hp hlt]; simp; positivity
    · push Not at hlt
      rw [hn, abs_mul, abs_div, abs_of_pos hp, abs_of_pos (by linarith : 0 < Gf τ q.1 + τ)]
      have h1 : τ / Gf τ q.1 ≤ τ / ε := div_le_div_of_nonneg_left (by linarith) hε hlt
      calc |LE.ld 1 φ (Gf τ q.1)| / Gf τ q.1 * (Gf τ q.1 + τ) = |LE.ld 1 φ (Gf τ q.1)| * (1 + τ / Gf τ q.1) := by
            field_simp
        _ ≤ C1 * (1 + τ / ε) := mul_le_mul (hC1 _ hp) (by linarith) (by positivity) n1
  refine ⟨⟨C0, fun q => ⟨fun hq => ?_, ?_⟩⟩, ⟨C1 * (1 + τ / ε), fun q => ?_⟩, ⟨C1 * (1 + τ / ε), fun q => ?_⟩⟩
  · rw [ev_phiS, h0 _ (by linarith)]; simp
  · have := hC0 _ (GR_pos q)
    rw [LE.ld, iteratedDeriv_zero, Real.exp_log (GR_pos q)] at this
    rw [ev_phiS, Complex.norm_real, Real.norm_eq_abs]; exact this
  · rw [ev_th_phi hτ]; exact key q
  · rw [ev_thb_phi hτ]; exact key q
end Formalism.FourierDecayAlt.P.MAx2.J0
