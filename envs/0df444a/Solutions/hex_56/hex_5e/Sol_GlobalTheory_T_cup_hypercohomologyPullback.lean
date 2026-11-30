-- Prove2me | solution 1 for GlobalTheory.T.cup_hypercohomologyPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:18:44.812221+00:00
-- url     : https://prove2.me/submissions/0c14483b-930d-4cff-88b2-6c0d6983a366

import Mathlib
import Definitions.hex_4b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullback
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
import Theorems.hex_15.hex_e0.Thm_GlobalTheory_EtC_Pair_cup_pull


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] {I J K : Cx R} (μ : Pair I J K) {E E' : Spc} (f : E ⟶ E') {n m k : ℤ} (hk : n + m = k) a b, cpull ((chains R).map f) K k (μ.cup E' hk a b) = μ.cup E hk (cpull ((chains R).map f) I n a) (cpull ((chains R).map f) J m b) := by
  first | (exact @GlobalTheory.EtC.Pair.cup_pull) | (exact GlobalTheory.EtC.Pair.cup_pull) | (intros; apply GlobalTheory.EtC.Pair.cup_pull  <;> assumption)
end _root_.GlobalTheory.T
