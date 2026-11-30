-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.lineIdeal_le_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:29:27.427713+00:00
-- url     : https://prove2.me/submissions/30a8457d-e4d1-4a4e-8fb8-09ef1f1d289f

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_d8.hex_03.Thm_Nikodym_LowerBound_liftPt_add
import Theorems.hex_36.hex_ea.Thm_Nikodym_LowerBound_liftPt_smul
import Theorems.hex_87.hex_dc.Thm_Nikodym_LowerBound_lineIdeal_le_pointIdeal


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (e : E) (a : F) :
    P.lineIdeal (K := K) e ≤ pointIdeal (liftPt (P.b e + a • P.v e)) := by
  rw [liftPt_add, liftPt_smul]
  exact LowerBound.lineIdeal_le_pointIdeal _ _ _
end Nikodym.LowerBound.PrivateFamily
