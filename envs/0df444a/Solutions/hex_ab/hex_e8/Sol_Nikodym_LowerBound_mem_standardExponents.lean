-- Prove2me | solution 1 for Nikodym.LowerBound.mem_standardExponents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:04:16.795851+00:00
-- url     : https://prove2.me/submissions/91365e76-0747-43b4-88ae-4e6853b36303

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
    α ∈ standardExponents I ↔ α ∉ leadingExponents I :=
  Iff.rfl
end Nikodym.LowerBound
