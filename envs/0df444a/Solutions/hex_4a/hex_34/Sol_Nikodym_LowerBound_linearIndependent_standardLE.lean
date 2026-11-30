-- Prove2me | solution 1 for Nikodym.LowerBound.linearIndependent_standardLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:46:56.656296+00:00
-- url     : https://prove2.me/submissions/7d4c450a-5f57-48ca-87ed-88f0c7e22ab6

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Theorems.hex_b1.hex_22.Thm_Nikodym_LowerBound_linearIndependent_standard
import Theorems.hex_60.hex_ad.Thm_Nikodym_LowerBound_mem_standardLE

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    LinearIndependent K
      (fun α : standardLE I t ↦ Ideal.Quotient.mk I (monomial (α : Fin d →₀ ℕ) (1 : K))) := by
  have := (linearIndependent_standard I).comp
    (fun α : standardLE I t ↦ (⟨α, (mem_standardLE.mp α.2).1⟩ : standardExponents I))
    (fun α β h ↦ Subtype.ext (Subtype.mk.inj h))
  simpa [Function.comp_def] using this
end Nikodym.LowerBound
