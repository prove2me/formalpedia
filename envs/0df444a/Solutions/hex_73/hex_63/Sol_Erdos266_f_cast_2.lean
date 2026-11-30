-- Prove2me | solution 2 for Erdos266.f_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:13:31.038006+00:00
-- url     : https://prove2.me/submissions/6bb0c290-aed2-4c5e-ba23-b7396ac463b7

module
public import Definitions.hex_11.hex_53.Def_Erdos266_Defs
public import Definitions.hex_4a.hex_9e.Def_Erdos266_Glue
public import Definitions.hex_9a.hex_82.Def_Erdos266_Reduction
public import Theorems.hex_b7.hex_73.Thm_Erdos266_f_ratCast


set_option autoImplicit false
@[expose] public section
public section
open Erdos266
open Finset
variable {a : ℕ → ℕ}
namespace Erdos266
theorem _root_.solution (i n : ℕ) :
    f i ((a n : ℕ) : ℝ)
      = (((∏ k ∈ range i, ((a n : ℚ) + tSeq k))⁻¹ : ℚ) : ℝ) := by
  have : ((a n : ℕ) : ℝ) = (((a n : ℚ)) : ℝ) := by push_cast; rfl
  rw [this, f_ratCast]
end Erdos266
