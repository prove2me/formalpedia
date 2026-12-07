-- Prove2me | solution 2 for Nikodym.LowerBound.mem_leadingExponents
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:02.05956+00:00
-- url     : https://prove2.me/submissions/51ddf321-745e-4226-9744-c598c0cd4c34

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
  exact Iff.rfl
