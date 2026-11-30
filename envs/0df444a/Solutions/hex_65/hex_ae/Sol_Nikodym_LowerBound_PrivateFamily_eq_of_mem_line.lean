-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.eq_of_mem_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:21:31.181437+00:00
-- url     : https://prove2.me/submissions/060ee8c9-663a-4457-bf54-4fa5e9ef9fdf

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution {e f : E} (h : ∃ t : F, P.b f = P.b e + t • P.v e) : f = e := by
  obtain ⟨t, ht⟩ := h
  exact P.anchor_private e f t ht
end Nikodym.LowerBound.PrivateFamily
