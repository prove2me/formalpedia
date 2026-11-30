-- Prove2me | solution 1 for GlobalTheory.HodgeConjLength.mk_mem_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:30:16.11185+00:00
-- url     : https://prove2.me/submissions/8af31e06-5a44-4b26-bd29-8c0fa63f9d8a

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison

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
variable {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]
namespace GlobalTheory.HodgeConjLength
theorem _root_.solution [IsDomain R] (P : Submodule R A) (x : A) :
    (Submodule.Quotient.mk x : A ⧸ P) ∈ torsion R (A ⧸ P) ↔ ∃ r : R, r ≠ 0 ∧ r • x ∈ P := by
  rw [mem_torsion_iff]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, nonZeroDivisors.coe_ne_zero r, ?_⟩
    rwa [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hr
  · rintro ⟨r, hr, h⟩
    refine ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, ?_⟩
    rwa [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
end GlobalTheory.HodgeConjLength
