-- Prove2me | solution 1 for Nikodym.LowerBound.coe_standardLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:45:58.390722+00:00
-- url     : https://prove2.me/submissions/dff41bd1-3222-478f-9b0b-c73c2f21b0ec

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Theorems.hex_60.hex_ad.Thm_Nikodym_LowerBound_mem_standardLE

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    (↑(standardLE I t) : Set (Fin d →₀ ℕ)) = {α ∈ standardExponents I | α.degree ≤ t} := by
  ext α
  simp only [Finset.mem_coe, mem_standardLE, Set.mem_setOf_eq]
end Nikodym.LowerBound
