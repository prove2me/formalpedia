-- Prove2me | solution 2 for Nikodym.LowerBound.mem_standardExponents
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:09.135784+00:00
-- url     : https://prove2.me/submissions/9468f650-c0f2-4aeb-b757-d892ef8ec979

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
    α ∈ standardExponents I ↔ α ∉ leadingExponents I := by 
  exact Iff.rfl
