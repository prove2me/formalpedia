-- Prove2me | solution 2 for PretorsionImageClosed.LinearQuiver.unit_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:51.838496+00:00
-- url     : https://prove2.me/submissions/27a59e14-52be-4ebe-a5e4-24b5f9a2c11e

module
public import Definitions.hex_93.hex_d3.Def_PretorsionImageClosed_LinearQuiver_Interval
public import Definitions.hex_bd.hex_b3.Def_PretorsionImageClosed_Subobjects_Preimage
public import Definitions.hex_0f.hex_7b.Def_PretorsionImageClosed_Length_Representations
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Definitions.hex_ac.hex_21.Def_PretorsionImageClosed_LinearQuiver_Hom
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
open PretorsionImageClosed.LinearQuiver
universe u
variable (k : Type u) [Field k] {n : ℕ}
theorem solution (c d i : Fin n) : (unit k c d i : k) = if c ≤ i ∧ i ≤ d then 1 else 0 := by 
  rfl
