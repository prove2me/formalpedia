-- Prove2me | solution 1 for GlobalTheory.Harm.rowHighest_le_harmonicSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:06:30.153084+00:00
-- url     : https://prove2.me/submissions/42e1d93b-fd92-4fed-9e16-8ed61c5cd654

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
variable {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ} {P : Poly R T p q κ}
variable (R c c')
namespace GlobalTheory.Harm
theorem _root_.solution : rowHighest R c c' ≤ harmonicSubmodule R T p q κ :=
  fun _ => isHarmonic_of_mem_rowHighest
end GlobalTheory.Harm
