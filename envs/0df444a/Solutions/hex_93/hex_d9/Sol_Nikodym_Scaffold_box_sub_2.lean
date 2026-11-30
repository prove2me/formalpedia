-- Prove2me | solution 2 for Nikodym.Scaffold.box_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:58:47.288684+00:00
-- url     : https://prove2.me/submissions/eed2c328-1b6d-449a-9044-fed9f239e9ac

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_e6.hex_43.Thm_Nikodym_Scaffold_box_neg
import Theorems.hex_82.hex_2c.Thm_Nikodym_Scaffold_box_add

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution {x y : R} {S T : ℝ} (hx : x ∈ box σ S) (hy : y ∈ box σ T) :
    x - y ∈ box σ (S + T) :=
  sub_eq_add_neg x y ▸ box_add hx (box_neg hy)
end Nikodym.Scaffold
