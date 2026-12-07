-- Prove2me | solution 2 for AaronsonAmbainis.Bridge.hasDegreeLE01_iff_hasDegLE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:56:30.712485+00:00
-- url     : https://prove2.me/submissions/c9bc3ca4-2757-465b-85e1-4ce97ba3ad1a

import Definitions.hex_45.hex_d7.Def_AaronsonAmbainis_Bridge_Basic
import Definitions.hex_00.hex_ba.Def_AaronsonAmbainis_Bridge_ZeroOne
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
theorem solution {f : Cube ι → ℝ} {d : ℕ} :
    HasDegreeLE01 f d ↔ HasDegLE (fun b => if b then (1 : ℝ) else 0) f d := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
