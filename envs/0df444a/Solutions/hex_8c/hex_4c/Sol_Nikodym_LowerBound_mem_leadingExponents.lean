-- Prove2me | solution 1 for Nikodym.LowerBound.mem_leadingExponents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:33:23.317589+00:00
-- url     : https://prove2.me/submissions/11e9ef6d-5a7b-4be6-8052-d581ca0d8000

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution {α : Fin d →₀ ℕ} :
    α ∈ leadingExponents I ↔ ∃ f ∈ I, f ≠ 0 ∧ degLex.degree f = α :=
  Iff.rfl
end Nikodym.LowerBound
