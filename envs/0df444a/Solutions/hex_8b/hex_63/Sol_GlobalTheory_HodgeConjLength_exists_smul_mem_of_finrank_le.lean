-- Prove2me | solution 1 for GlobalTheory.HodgeConjLength.exists_smul_mem_of_finrank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:56:49.928612+00:00
-- url     : https://prove2.me/submissions/2b11c9fa-1d30-492f-8393-35f37c6b4410

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
import Theorems.hex_b6.hex_5a.Thm_GlobalTheory_HodgeConjLength_mk_mem_torsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {A B : Type} [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B] [Module.Finite R A]
namespace GlobalTheory.HodgeConjLength
theorem _root_.solution {P Q : Submodule R A} (h : P ≤ Q)
    (hr : finrank R Q ≤ finrank R P) (x : A) (hx : x ∈ Q) : ∃ r : R, r ≠ 0 ∧ r • x ∈ P := by
  have h1 := Submodule.finrank_quotient_add_finrank (P.comap Q.subtype)
  rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h1
  have h2 : finrank R (Q ⧸ P.comap Q.subtype) = 0 := by omega
  rw [Module.finrank_eq_zero_iff_isTorsion] at h2
  have h3 : (Submodule.Quotient.mk ⟨x, hx⟩ : Q ⧸ P.comap Q.subtype) ∈ torsion R _ :=
    (mem_torsion_iff _).2 (@h2 _)
  exact (mk_mem_torsion (P.comap Q.subtype) ⟨x, hx⟩).1 h3
end GlobalTheory.HodgeConjLength
