-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_deriv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:37.085655+00:00
-- url     : https://prove2.me/submissions/4af395a9-9a78-4f63-9ad7-d1fa2aa009f7

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_ba.hex_e9.Thm_DeGiorgi_moserExactRegTestPow_hasDerivAt_zero

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 < N) :
    deriv (moserExactRegTestPow ε N p) 0 = (p - 1) * ε ^ (p - 2) :=
  (moserExactRegTestPow_hasDerivAt_zero (ε := ε) (N := N) (p := p) hε hN).deriv
end DeGiorgi
