-- Prove2me | solution 1 for Nikodym.LowerBound.standardSet_downClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:48:27.15313+00:00
-- url     : https://prove2.me/submissions/7418fb58-04da-493f-ae27-b93389887d36

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Theorems.hex_da.hex_c1.Thm_Nikodym_LowerBound_standardExponents_downClosed

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) :
    ∀ a ∈ standardSet I, ∀ b : Fin d → ℕ, (∀ i, b i ≤ a i) → b ∈ standardSet I := by
  intro a ha b hb
  exact standardExponents_downClosed I _ ha _ fun i ↦ by
    simpa [Finsupp.coe_equivFunOnFinite_symm] using hb i
end Nikodym.LowerBound
