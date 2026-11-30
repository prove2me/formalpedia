-- Prove2me | solution 1 for Nikodym.LowerBound.degree_mem_leadingExponents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:45:40.925084+00:00
-- url     : https://prove2.me/submissions/ed48ca5e-a301-4211-ae0a-8752cb09eb3f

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
theorem _root_.solution {f : MvPolynomial (Fin d) K} (hf : f ∈ I) (hf0 : f ≠ 0) :
    degLex.degree f ∈ leadingExponents I :=
  ⟨f, hf, hf0, rfl⟩
end Nikodym.LowerBound
