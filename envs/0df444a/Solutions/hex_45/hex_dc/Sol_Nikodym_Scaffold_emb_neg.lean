-- Prove2me | solution 1 for Nikodym.Scaffold.emb_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:05:48.219251+00:00
-- url     : https://prove2.me/submissions/96058dc8-d9fd-402d-ad64-89d2bb35f27d

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
namespace Nikodym.Scaffold
theorem _root_.solution (x : R) : emb σ (-x) = -emb σ x := map_neg _ x
end Nikodym.Scaffold
