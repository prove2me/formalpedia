-- Prove2me | solution 1 for MixedPB.equal_split_fully_funds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:07:35.510202+00:00
-- url     : https://prove2.me/submissions/14e5fe2e-0036-4759-8e1a-ea50480a5669

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB.ESMSLemma
open MixedPB

lemma es_sum {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) (P₀ : Finset P) :
    ∑ i, equalSplitPayment I P₀ i = costSet I P₀ := by
  unfold equalSplitPayment costSet
  have h1 : ∀ i : Fin n, ∑ p ∈ P₀ ∩ I.approvals i, I.cost p / ((supporters I p).card : ℝ) =
      ∑ p ∈ P₀, if i ∈ supporters I p then I.cost p / ((supporters I p).card : ℝ) else 0 := by
    intro i
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [supporters]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun i => i ∈ supporters I p) = supporters I p := by
    ext i; simp
  rw [this, Finset.sum_const, nsmul_eq_mul]
  have hk : (0 : ℝ) < (supporters I p).card := by
    exact_mod_cast (I.support_nonempty p).card_pos
  field_simp

end MixedPB.ESMSLemma

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) :
    (∀ i, 0 ≤ equalSplitPayment I P₀ i) ∧ ∑ i, equalSplitPayment I P₀ i = costSet I P₀ := by
  refine ⟨fun i => Finset.sum_nonneg fun p _ => div_nonneg (I.cost_pos p).le (Nat.cast_nonneg _),
    MixedPB.ESMSLemma.es_sum I P₀⟩
