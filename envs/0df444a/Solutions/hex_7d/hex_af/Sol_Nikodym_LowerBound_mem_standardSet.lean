-- Prove2me | solution 1 for Nikodym.LowerBound.mem_standardSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:46:08.980358+00:00
-- url     : https://prove2.me/submissions/e68ae462-8e8a-4afc-a1b4-a812ad3b480d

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
theorem _root_.solution {a : Fin d → ℕ} :
    a ∈ standardSet I ↔ Finsupp.equivFunOnFinite.symm a ∈ standardExponents I :=
  Iff.rfl
end Nikodym.LowerBound
