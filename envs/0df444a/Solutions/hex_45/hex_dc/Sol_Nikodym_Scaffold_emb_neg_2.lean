-- Prove2me | solution 2 for Nikodym.Scaffold.emb_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:13:07.872178+00:00
-- url     : https://prove2.me/submissions/85abc425-fa57-4641-8e0e-021f1c7a2b74

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
theorem solution (x : R) : emb σ (-x) = -emb σ x := by 
  first | rfl | exact map_neg _ _
