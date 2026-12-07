-- Prove2me | solution 2 for Nikodym.Scaffold.mem_box
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:56:22.810036+00:00
-- url     : https://prove2.me/submissions/237c77f3-1151-4906-b8c1-630d0b083577

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
theorem solution {x : R} {T : ℝ} : x ∈ box σ T ↔ ∀ i, |σ i x| ≤ T := by 
  exact Iff.rfl
