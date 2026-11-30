-- Prove2me | solution 1 for Nikodym.Scaffold.emb_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:05:54.77206+00:00
-- url     : https://prove2.me/submissions/1e97c0c3-0b1c-4ee2-a1fd-2e801de7cf7f

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
namespace Nikodym.Scaffold
theorem _root_.solution (x y : R) : emb σ (x - y) = emb σ x - emb σ y := map_sub _ x y
end Nikodym.Scaffold
