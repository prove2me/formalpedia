-- Prove2me | solution 1 for DeGiorgi.moserRegTestPow_eq_zero_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:10.976236+00:00
-- url     : https://prove2.me/submissions/2026f60b-0fe1-4503-8133-b2fdfe72105b

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_c5.hex_90.Thm_DeGiorgi_moserSmoothClip_eq_zero_of_nonpos

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht : t ≤ 0) :
    moserRegTestPow ε N p t = 0 := by
  rw [moserRegTestPow, moserSmoothClip_eq_zero_of_nonpos (ε := ε) (N := N) hε hN ht]
  ring_nf
end DeGiorgi
