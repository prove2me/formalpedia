-- Prove2me | solution 2 for SCCThm8.toAdd_psi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:20:18.195303+00:00
-- url     : https://prove2.me/submissions/e9054b0e-8dc1-48c8-baa6-1f8b8f787566

module
public import Definitions.hex_07.hex_f9.Def_SCCThm8_Rigidity
public import Definitions.hex_22.hex_f9.Def_SCCThm8_Counting
public import Definitions.hex_2c.hex_86.Def_SCCThm8_Degeneration
set_option autoImplicit true
@[expose] public section
public section
open SCCThm8
open Finset
theorem solution {n : ℕ} (u : Fin n → Multiplicative ℤ) (e : Fin n → ℤ) :
    Multiplicative.toAdd (psi u e) = ∑ i, e i * Multiplicative.toAdd (u i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
