-- Prove2me | solution 1 for Nikodym.Scaffold.emb_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:05:51.18743+00:00
-- url     : https://prove2.me/submissions/c5d4aa3d-7b43-4c2e-97cd-c4043983243b

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
namespace Nikodym.Scaffold
theorem _root_.solution : emb σ (0 : R) = 0 := map_zero _
end Nikodym.Scaffold
