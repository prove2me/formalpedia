-- Prove2me | solution 1 for GlobalTheory.Harm.mem_rowHighest_iff_of_charZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:48:23.811051+00:00
-- url     : https://prove2.me/submissions/70073cc1-cf1d-47b1-b6dd-621be9710b44

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Theorems.hex_d3.hex_b7.Thm_GlobalTheory_Harm_rowAdd_eq_self_of_forall_int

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
namespace GlobalTheory.Harm
theorem _root_.solution [IsDomain R] [CharZero R] :
    P ∈ rowHighest R c c' ↔ IsHarmonic P ∧
    (∀ t a, ∀ m ∈ P.support, ∑ k, m (xVar t a k) = partOf (c t) a) ∧
    (∀ t b, ∀ m ∈ P.support, ∑ k, m (yVar t b k) = partOf (c' t) b) ∧
    (∀ t a b, a < b → ∀ s : R, rowAddX t a b s P = P) ∧
    ∀ t a b, a < b → ∀ s : R, rowAddY t a b s P = P := by
  rw [mem_rowHighest_iff_support]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr ?_ ?_)))
  · exact ⟨fun h t a b hab => rowAdd_eq_self_of_forall_int (h t a b hab),
      fun h t a b hab s => h t a b hab s⟩
  · exact ⟨fun h t a b hab => rowAdd_eq_self_of_forall_int (h t a b hab),
      fun h t a b hab s => h t a b hab s⟩
end GlobalTheory.Harm
