-- Prove2me | solution 1 for DeGiorgi.moserExactRegPow_deriv_eq_shifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:29.63542+00:00
-- url     : https://prove2.me/submissions/18d5ef70-ea4c-4c60-a2fd-2700d776314a

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_c9.hex_a5.Thm_DeGiorgi_moserExactRegPow_hasDerivAt_shifted

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (htN : t < N) :
    deriv (moserExactRegPow ε N p) t = (p / 2) * (ε + t) ^ (p / 2 - 1) :=
  (moserExactRegPow_hasDerivAt_shifted (ε := ε) (N := N) (p := p) hε ht0 htN).deriv
end DeGiorgi
