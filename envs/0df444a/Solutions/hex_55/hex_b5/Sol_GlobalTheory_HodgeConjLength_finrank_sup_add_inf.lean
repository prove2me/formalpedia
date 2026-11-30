-- Prove2me | solution 1 for GlobalTheory.HodgeConjLength.finrank_sup_add_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:57:10.4017+00:00
-- url     : https://prove2.me/submissions/2032fe09-31ed-4da0-97b0-1e462e56333e

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
import Theorems.hex_ab.hex_35.Thm_GlobalTheory_HodgeConjLength_coe_torsMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HodgeConjLength.coe_torsMap

set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {A B : Type} [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B] [Module.Finite R A]
namespace GlobalTheory.HodgeConjLength
theorem _root_.solution (P Q : Submodule R A) :
    finrank R (P ⊔ Q : Submodule R A) + finrank R (P ⊓ Q : Submodule R A) =
      finrank R P + finrank R Q := by
  have h := Submodule.rank_sup_add_rank_inf_eq P Q
  simp only [← Module.finrank_eq_rank] at h
  exact_mod_cast h
end GlobalTheory.HodgeConjLength
