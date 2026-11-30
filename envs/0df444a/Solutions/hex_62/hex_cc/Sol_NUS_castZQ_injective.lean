-- Prove2me | solution 1 for NUS.castZQ_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:27:55.486529+00:00
-- url     : https://prove2.me/submissions/8a2385ab-bf22-4122-a8f2-e54229946994

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant

set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
theorem _root_.solution {n : ℕ} : Function.Injective (castZQ (n := n)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  change ((x i : ℤ) : ℚ) = ((y i : ℤ) : ℚ) at hi
  exact_mod_cast hi
end NUS
