-- Prove2me | solution 1 for GlobalTheory.Harm.sum_partOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:09:22.304879+00:00
-- url     : https://prove2.me/submissions/cf9d9b45-8843-43f4-bac3-d83330c8db3d

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_9a.hex_2d.Thm_GlobalTheory_Harm_sum_smul_sum_lead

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
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution {m : ℕ} (c : Fin m → ℕ) : ∑ a, partOf c a = partSize c := by
  have := sum_smul_sum_lead c (fun _ => (1 : ℕ))
  simp only [smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
  rw [← this, partSize]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
end GlobalTheory.Harm
