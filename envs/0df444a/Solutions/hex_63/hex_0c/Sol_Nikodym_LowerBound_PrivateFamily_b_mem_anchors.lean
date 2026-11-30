-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.b_mem_anchors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:43:55.067333+00:00
-- url     : https://prove2.me/submissions/ef8c3712-0aae-4595-b5fd-7169a608719a

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_fe.hex_c7.Thm_Nikodym_LowerBound_PrivateFamily_mem_anchors

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (e : E) : P.b e ∈ P.anchors :=
  P.mem_anchors.mpr ⟨e, rfl⟩
end Nikodym.LowerBound.PrivateFamily
