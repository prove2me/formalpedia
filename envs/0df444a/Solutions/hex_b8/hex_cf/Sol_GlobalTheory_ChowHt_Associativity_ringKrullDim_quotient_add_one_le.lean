-- Prove2me | solution 1 for GlobalTheory.ChowHt.Associativity.ringKrullDim_quotient_add_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:24:03.101991+00:00
-- url     : https://prove2.me/submissions/44d9794d-6d23-4084-9910-af99f946d914

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {k : Type} [Field k] {N : ℕ}
local notation "S" => MvPolynomial (Fin N) k
namespace GlobalTheory.ChowHt.Associativity
theorem _root_.solution {P I : Ideal S} [P.IsPrime] (h : P < I) :
    ringKrullDim (S ⧸ I) + 1 ≤ ringKrullDim (S ⧸ P) := by
  obtain ⟨a, ha, haP⟩ := SetLike.exists_of_lt h
  exact ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor h.le)
    (Ideal.Quotient.factor_surjective _) (r := Ideal.Quotient.mk P a)
    (mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]))
    (by rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact ha)
end GlobalTheory.ChowHt.Associativity
