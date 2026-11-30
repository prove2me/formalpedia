-- Prove2me | solution 1 for Nikodym.Scaffold.emb_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:05:51.665647+00:00
-- url     : https://prove2.me/submissions/b01cd45e-3229-4125-9645-75e44e223e70

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
namespace Nikodym.Scaffold
theorem _root_.solution (z : ℤ) (x : R) : emb σ (z • x) = z • emb σ x := map_zsmul _ z x
end Nikodym.Scaffold
