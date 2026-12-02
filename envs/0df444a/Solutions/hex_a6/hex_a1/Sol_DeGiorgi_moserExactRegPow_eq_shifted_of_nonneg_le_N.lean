-- Prove2me | solution 1 for DeGiorgi.moserExactRegPow_eq_shifted_of_nonneg_le_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:40:07.908829+00:00
-- url     : https://prove2.me/submissions/05dc4d23-b4cc-47f3-b4f4-dcfd78fad6f5

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_10.hex_be.Thm_DeGiorgi_moserExactInput_eq_self_of_nonneg_le_N

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (htN : t ≤ N) :
    moserExactRegPow ε N p t = (ε + t) ^ (p / 2) - ε ^ (p / 2) := by
  rw [moserExactRegPow, moserExactInput_eq_self_of_nonneg_le_N (ε := ε) hε ht0 htN]
end DeGiorgi
