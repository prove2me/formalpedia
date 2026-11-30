-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.card_filter_on_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:04:04.473186+00:00
-- url     : https://prove2.me/submissions/5513bd49-739d-4ac0-a5c1-5830724fbac3

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_da.hex_5f.Thm_Nikodym_LowerBound_PrivateFamily_filter_on_line_eq

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (e : E)
    [DecidablePred fun f : E ↦ ∃ t : F, P.b f = P.b e + t • P.v e] :
    #(univ.filter fun f : E ↦ ∃ t : F, P.b f = P.b e + t • P.v e) = 1 := by
  rw [P.filter_on_line_eq e, card_singleton]
end Nikodym.LowerBound.PrivateFamily
