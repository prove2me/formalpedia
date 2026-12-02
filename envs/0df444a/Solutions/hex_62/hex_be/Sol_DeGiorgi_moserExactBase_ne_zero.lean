-- Prove2me | solution 1 for DeGiorgi.moserExactBase_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:13.931158+00:00
-- url     : https://prove2.me/submissions/8498f04c-e1cb-484b-81b0-ed9d8c597e49

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_04.hex_53.Thm_DeGiorgi_moserExactInput_lower_bound

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ∀ t : ℝ, ε + moserExactInput ε N t ≠ 0 := by
  intro t
  have hbase_lb : ε / 2 ≤ ε + moserExactInput ε N t := by
    have hinput_lb := moserExactInput_lower_bound (ε := ε) (N := N) hε hN (t := t)
    linarith
  have hbase_pos : 0 < ε + moserExactInput ε N t := by
    have : 0 < ε / 2 := by positivity
    exact lt_of_lt_of_le this hbase_lb
  exact hbase_pos.ne'
end DeGiorgi
