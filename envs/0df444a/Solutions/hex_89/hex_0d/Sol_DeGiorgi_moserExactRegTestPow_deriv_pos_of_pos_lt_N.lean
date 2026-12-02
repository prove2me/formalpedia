-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_deriv_pos_of_pos_lt_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:28.233258+00:00
-- url     : https://prove2.me/submissions/b7cc6eca-f38e-4350-94f5-8b341d02ed4d

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_00.hex_c4.Thm_DeGiorgi_moserExactRegTestPow_deriv_eq_shifted

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (hp : 1 < p)
    (ht0 : 0 < t) (htN : t < N) :
    0 < deriv (moserExactRegTestPow ε N p) t := by
  rw [moserExactRegTestPow_deriv_eq_shifted (ε := ε) (N := N) (p := p) hε ht0 htN]
  have hp1 : 0 < p - 1 := by linarith
  exact mul_pos hp1 (Real.rpow_pos_of_pos (by linarith) _)
end DeGiorgi
