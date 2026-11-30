-- Prove2me | solution 1 for Nikodym.LowerBound.mem_standardLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:50:05.651877+00:00
-- url     : https://prove2.me/submissions/7d95eb8a-5585-4fa2-a6f8-9ec3fe39d80a

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Theorems.hex_26.hex_5a.Thm_Nikodym_LowerBound_mem_exponentsLE


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution {t : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ standardLE I t ↔ α ∈ standardExponents I ∧ α.degree ≤ t := by
  classical
  simp [standardLE, mem_exponentsLE, and_comm]
end Nikodym.LowerBound
