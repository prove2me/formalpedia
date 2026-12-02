-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_deriv_pos_of_nonneg_lt_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:48:25.413165+00:00
-- url     : https://prove2.me/submissions/2ef1919b-6681-462f-ad3a-871c70172017

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_88.hex_9f.Thm_DeGiorgi_moserExactRegTestPow_deriv_eq_zero
import Theorems.hex_89.hex_0d.Thm_DeGiorgi_moserExactRegTestPow_deriv_pos_of_pos_lt_N

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (hp : 1 < p)
    (ht0 : 0 ≤ t) (htN : t < N) :
    0 < deriv (moserExactRegTestPow ε N p) t := by
  by_cases hzero : t = 0
  · subst hzero
    have hNpos : 0 < N := by linarith
    rw [moserExactRegTestPow_deriv_eq_zero (ε := ε) (N := N) (p := p) hε hNpos]
    have hp1 : 0 < p - 1 := by linarith
    exact mul_pos hp1 (Real.rpow_pos_of_pos hε _)
  · exact moserExactRegTestPow_deriv_pos_of_pos_lt_N (ε := ε) (N := N) (p := p)
      hε hp (lt_of_le_of_ne ht0 (Ne.symm hzero)) htN
end DeGiorgi
