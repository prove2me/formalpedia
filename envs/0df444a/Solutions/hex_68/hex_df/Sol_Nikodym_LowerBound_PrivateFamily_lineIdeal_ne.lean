-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.lineIdeal_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:50:59.115232+00:00
-- url     : https://prove2.me/submissions/fb690c33-1a31-4c63-b9b5-1dc7b436a06c

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_ff.hex_5b.Thm_Nikodym_LowerBound_PrivateFamily_eq_of_lineIdeal_le_pointIdeal
import Theorems.hex_d5.hex_53.Thm_Nikodym_LowerBound_lineIdeal_le_pointIdeal_self


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution {e f : E} (hef : e ≠ f) :
    LowerBound.lineIdeal (liftPt (K := K) (P.b e)) (liftPt (P.v e)) ≠
      LowerBound.lineIdeal (liftPt (P.b f)) (liftPt (P.v f)) := by
  intro heq
  refine hef (P.eq_of_lineIdeal_le_pointIdeal (K := K) ?_).symm
  change LowerBound.lineIdeal (liftPt (P.b e)) (liftPt (P.v e)) ≤ _
  rw [heq]
  exact lineIdeal_le_pointIdeal_self _ _
end Nikodym.LowerBound.PrivateFamily
