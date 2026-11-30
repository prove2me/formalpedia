-- Prove2me | solution 1 for GlobalTheory.T.cup_eq_class_of_isAW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:16:29.504533+00:00
-- url     : https://prove2.me/submissions/cf013f5f-eae9-41ac-9caf-6d142ed49581

import Mathlib
import Definitions.hex_06.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupEqClassOfIsAW
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_31.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupEqClassOfIsAWStatement
import Theorems.hex_9a.hex_4d.Thm_GlobalTheory_EtC_Pair_cup_spec_full


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] {I J K : Cx R} (μ : Pair I J K) {E : Spc} {n m k : ℤ} (hk : n + m = k), (∀ (α : Cocycle ((chains R).obj E) I n) (β : Cocycle ((chains R).obj E) J m), ∃ γ : Cocycle ((chains R).obj E) K k, μ.IsAW hk α.1 β.1 γ.1) ∧ ∀ (α : Cocycle ((chains R).obj E) I n) (β : Cocycle ((chains R).obj E) J m) (γ : Cocycle ((chains R).obj E) K k), μ.IsAW hk α.1 β.1 γ.1 → μ.cup E hk (CohomologyClass.mk α) (CohomologyClass.mk β) = CohomologyClass.mk γ := by
  first | (exact @GlobalTheory.EtC.Pair.cup_spec_full) | (exact GlobalTheory.EtC.Pair.cup_spec_full) | (intros; apply GlobalTheory.EtC.Pair.cup_spec_full  <;> assumption)
end _root_.GlobalTheory.T
