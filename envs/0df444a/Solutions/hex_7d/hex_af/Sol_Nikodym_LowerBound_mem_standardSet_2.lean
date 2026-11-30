-- Prove2me | solution 2 for Nikodym.LowerBound.mem_standardSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:46:13.204512+00:00
-- url     : https://prove2.me/submissions/ff46d1ac-e36e-498b-bdc1-7a5cb3524e21

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

set_option maxHeartbeats 400000 in
theorem solution {a : Fin d → ℕ} :
    a ∈ standardSet I ↔ Finsupp.equivFunOnFinite.symm a ∈ standardExponents I := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [standardExponents, standardSet]; done)
  | (simp [standardExponents, standardSet] <;> ring)
  | (unfold standardExponents standardSet <;> simp)
  | (simp only [standardExponents, standardSet] <;> rfl)
