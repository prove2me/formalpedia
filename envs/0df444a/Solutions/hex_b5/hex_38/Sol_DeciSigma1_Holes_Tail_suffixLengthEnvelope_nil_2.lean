-- Prove2me | solution 2 for DeciSigma1.Holes.Tail.suffixLengthEnvelope_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:00.776369+00:00
-- url     : https://prove2.me/submissions/dca7370b-f680-4745-a586-8957022ce52d

module
public import Definitions.hex_61.hex_c9.Def_LeanPool_DeciSigma1_Holes_Tail_Rays
public import Definitions.hex_77.hex_77.Def_LeanPool_DeciSigma1_Holes_Tail_ClosedFactors
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Tail
open DeciSigma1.Words
variable {α S : Type} {k : ℕ}
theorem solution (m N b : ℕ) : suffixLengthEnvelope m N [] b = b := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold suffixLengthEnvelope; first | rfl | simp_all | ring | omega | grind | aesop)
