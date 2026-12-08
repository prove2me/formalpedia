-- Prove2me | solution 2 for UpperTheory.HF.LocStab.adjoin_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:03.95432+00:00
-- url     : https://prove2.me/submissions/b3a892eb-7a0a-4d95-87ee-2644e8589b37

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]
theorem solution {α : E} (hα : IntermediateField.adjoin ℚ {α} = ⊤) :
    Algebra.adjoin ℚ {α} = ⊤ := by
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
  | (try unfold Algebra.adjoin; first | rfl | simp_all | ring | omega | grind | aesop)
