-- Prove2me | solution 2 for PretorsionImageClosed.LinearQuiver.canonicalHom_le_rfl_eq_intervalIncl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:15.103718+00:00
-- url     : https://prove2.me/submissions/c8d263f0-0060-4fb4-b826-26eb0ef27342

module
public import Definitions.hex_86.hex_ac.Def_PretorsionImageClosed_LinearQuiver_Indecomposables
public import Definitions.hex_0a.hex_77.Def_PretorsionImageClosed_Subcategories_Trace
public import Definitions.hex_c2.hex_7e.Def_PretorsionImageClosed_LinearQuiver_Subobjects
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits Statement
open PretorsionImageClosed.LinearQuiver
universe u
variable {k : Type u} [Field k] {n : ℕ}
theorem solution {a c d : Fin n} (hac : a ≤ c) :
    canonicalHom (k := k) hac (le_refl d) = intervalIncl k d hac := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
