-- Prove2me | solution 3 for Erdos266.f_ratCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:34:21.483802+00:00
-- url     : https://prove2.me/submissions/259a6b87-59de-4090-a495-2570b5349646

module
public import Definitions.hex_17.hex_79.Def_Erdos266_Enumeration
public import Definitions.hex_11.hex_53.Def_Erdos266_Defs

set_option autoImplicit false
@[expose] public section
public section
open Erdos266
open Finset
namespace Erdos266
theorem _root_.solution (i : ℕ) (q : ℚ) :
    f i (q : ℝ) = ((∏ j ∈ range i, (q + tSeq j))⁻¹ : ℚ) := by
  rw [f]
  push_cast
  rfl
end Erdos266
