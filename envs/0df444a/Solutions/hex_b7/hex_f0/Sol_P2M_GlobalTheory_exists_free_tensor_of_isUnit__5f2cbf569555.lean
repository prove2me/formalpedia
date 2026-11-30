-- Prove2me | solution 1 for P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:33:05.755913+00:00
-- url     : https://prove2.me/submissions/c24764f5-aa9d-461f-96cb-c4827f13ad87

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_f6.hex_dd.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_of_finiteType
import Theorems.hex_d1.hex_b4.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GenericFreeness
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
namespace GlobalTheory
namespace exists_free_tensor_of_isUnit
theorem _root_.solution.{w} (S : Type*) [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (M : Type*) [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] :
    ∃ a : R, a ≠ 0 ∧ ∀ (R' : Type w) [CommRing R'] [Algebra R R'],
      IsUnit (algebraMap R R' a) → Module.Free R' (R' ⊗[R] M) := by
  obtain ⟨a, ha0, ha⟩ := exists_hasBasisAway_of_finiteType (R := R) (A := S) M
  exact ⟨a, ha0, fun R' _ _ h => ha.free_tensor R' h⟩
end exists_free_tensor_of_isUnit
end GlobalTheory
