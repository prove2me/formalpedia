-- Prove2me | solution 2 for Erdos266.shiftTerm_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:41:15.697488+00:00
-- url     : https://prove2.me/submissions/e6a22986-db05-443e-98f0-1a6dc7c8d7ec

module
public import Definitions.hex_11.hex_53.Def_Erdos266_Defs
public import Definitions.hex_4a.hex_9e.Def_Erdos266_Glue
public import Definitions.hex_9a.hex_82.Def_Erdos266_Reduction
set_option autoImplicit false
@[expose] public section
public section
open Erdos266
open Finset
variable {a : ℕ → ℕ}
theorem solution (n k : ℕ) :
    ((a n : ℝ) + (tSeq k : ℝ))⁻¹ = ((((a n : ℚ) + tSeq k)⁻¹ : ℚ) : ℝ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
