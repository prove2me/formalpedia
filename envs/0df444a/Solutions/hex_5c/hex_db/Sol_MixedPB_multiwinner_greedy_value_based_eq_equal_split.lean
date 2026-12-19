-- Prove2me | solution 1 for MixedPB.multiwinner_greedy_value_based_eq_equal_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:03:07.036313+00:00
-- url     : https://prove2.me/submissions/1411930b-4a7c-4c8b-b7f1-204f9125a932

import Theorems.hex_0d.hex_57.Thm_MixedPB_multiwinner_greedy_variants_equivalent
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB.MWVBLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma early_inv (I : Instance n P) (B_G : ℝ) (S T : Finset P)
    (h : GreedyRun I B_G .earlyStopping S T)
    (hS : ∀ p ∈ S, ∀ q, q ∉ S → (supporters I q).card ≤ (supporters I p).card) :
    ∀ p ∈ T, ∀ q, q ∉ T → (supporters I q).card ≤ (supporters I p).card := by
  induction h with
  | stop S _ => exact hS
  | stop_early S p _ _ _ => exact hS
  | step_standard S T p hv => exact absurd hv (by decide)
  | step_early S T p _ hmax _ _ ih =>
    apply ih
    intro x hx q hq
    have hqS : q ∉ S := fun h => hq (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.1 hx with rfl | hxS
    · exact hmax.2 q hqS
    · exact hS x hxS q hqS

lemma value_eq (I : Instance n P) (hc : ∀ p, I.cost p = 1) (p : P) :
    projectValue I I.cost p = (supporters I p).card := by
  simp [projectValue, hc]

end MixedPB.MWVBLemma

open MixedPB MixedPB.MWVBLemma in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (v : GreedyVariant) (B_G B_MES : ℝ)
    (P₀ : Finset P) (hG : IsGreedyOutcome I v B_G ∅ P₀) (π : Fin n → ℝ) (vstar : ℝ)
    (hVB : IsValueBasedPayment I I.cost B_MES P₀ π vstar) :
    IsEqualSplitPayment I P₀ π := by
  have hc := hI.1
  have hE : IsGreedyOutcome I .earlyStopping B_G ∅ P₀ := by
    cases v
    · exact (multiwinner_greedy_variants_equivalent I hI B_G ∅ P₀).1 hG
    · exact hG
  have hinv := early_inv I B_G ∅ P₀ hE (by simp)
  obtain ⟨-, hthr, rfl⟩ := hVB
  have hv : ∀ p ∈ P₀, vstar ≤ projectValue I I.cost p := by
    intro p hp
    rw [value_eq I hc]
    rcases hthr with ⟨-, rfl⟩ | ⟨⟨q, hq, rfl⟩, -⟩
    · positivity
    · rw [value_eq I hc]; exact_mod_cast hinv p hp q hq.1
  funext i
  unfold valueBasedPayment equalSplitPayment
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [max_eq_left (hv p (Finset.mem_inter.1 hp).1), value_eq I hc]
