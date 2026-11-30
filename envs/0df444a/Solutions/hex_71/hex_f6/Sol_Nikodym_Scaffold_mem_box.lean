-- Prove2me | solution 1 for Nikodym.Scaffold.mem_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:43:42.988477+00:00
-- url     : https://prove2.me/submissions/a1148a59-e753-4704-bc08-14dfa075ca09

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
namespace Nikodym.Scaffold
theorem _root_.solution {x : R} {T : ℝ} : x ∈ box σ T ↔ ∀ i, |σ i x| ≤ T := Iff.rfl
end Nikodym.Scaffold
