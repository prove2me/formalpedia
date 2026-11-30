-- Prove2me | solution 1 for GlobalTheory.Harm.sum_smul_sum_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:47:41.362601+00:00
-- url     : https://prove2.me/submissions/e3c777c5-09f9-4d30-8f6e-702c2d71a918

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan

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
theorem _root_.solution {M : Type*} [AddCommMonoid M] {m : ℕ} (c : Fin m → ℕ) (w : Fin m → M) :
    ∑ i : Fin m, c i • ∑ a : Fin (i.val + 1), w (lead i a) = ∑ a : Fin m, partOf c a • w a := by
  have h (i : Fin m) : ∑ a : Fin (i.val + 1), w (lead i a) = ∑ a ∈ Finset.Iic i, w a := by
    refine Finset.sum_bij (fun a _ => lead i a) ?_ ?_ ?_ ?_
    · intro a _; simpa [Fin.le_def] using Nat.lt_succ_iff.mp a.isLt
    · intro a _ b _ h; exact Fin.castLE_injective _ h
    · intro b hb
      exact ⟨⟨b.val, Nat.lt_succ_iff.mpr (Fin.le_def.mp (Finset.mem_Iic.mp hb))⟩, Finset.mem_univ _, rfl⟩
    · intros; rfl
  simp only [h, partOf, Finset.smul_sum, Finset.sum_smul]
  exact Finset.sum_comm' (by simp)
end GlobalTheory.Harm
