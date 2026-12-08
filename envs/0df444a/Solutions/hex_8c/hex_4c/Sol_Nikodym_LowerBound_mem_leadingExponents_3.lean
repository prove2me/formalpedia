-- Prove2me | solution 3 for Nikodym.LowerBound.mem_leadingExponents
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:18:54.763357+00:00
-- url     : https://prove2.me/submissions/900952e8-9209-44fd-993c-378e1e2b0f23

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
theorem solution {α : Fin d →₀ ℕ} :
    α ∈ leadingExponents I ↔ ∃ f ∈ I, f ≠ 0 ∧ degLex.degree f = α := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold leadingExponents; try unfold degLex.degree; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
