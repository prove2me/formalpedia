-- Prove2me | solution 1 for MixedPB.mes_style_payment_ge_min_equal_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:22:19.680135+00:00
-- url     : https://prove2.me/submissions/cafeeda6-1ac4-4664-9961-bbbfebdd9681

import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB.MSInvLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma es_insert (I : Instance n P) (S : Finset P) (p : P) (hp : p ∉ S) (i : Fin n) :
    equalSplitPayment I (insert p S) i = equalSplitPayment I S i +
      (if i ∈ supporters I p then I.cost p / ((supporters I p).card : ℝ) else 0) := by
  unfold equalSplitPayment
  by_cases hi : p ∈ I.approvals i
  · have hs : i ∈ supporters I p := by simp [supporters, hi]
    rw [Finset.insert_inter_of_mem hi, Finset.sum_insert (fun h => hp (Finset.mem_inter.1 h).1),
      if_pos hs, add_comm]
  · have hs : i ∉ supporters I p := by simp [supporters, hi]
    rw [Finset.insert_inter_of_notMem hi, if_neg hs, add_zero]

lemma step_inv (I : Instance n P) (p : P) (s t : MESStyleState n P)
    (h : MESStyleStep I p s t) (hr : ∀ i, 0 ≤ s.remaining i) (i : Fin n) :
    0 ≤ t.remaining i ∧ t.remaining i ≤ s.remaining i ∧
      t.paid i + t.remaining i = s.paid i + s.remaining i ∧
      (0 < t.remaining i →
        s.paid i - equalSplitPayment I s.processed i ≤ t.paid i - equalSplitPayment I t.processed i) := by
  obtain ⟨hp, hproc, hcase⟩ := h
  rw [hproc, es_insert I _ p hp i]
  rcases hcase with ⟨-, ρ, ⟨hρ0, hρsum⟩, hrem, hpaid⟩ | ⟨-, hrem, hpaid⟩
  · rw [hrem, hpaid]
    by_cases hi : i ∈ supporters I p
    · simp only [if_pos hi]
      have hm0 : 0 ≤ min (s.remaining i) (ρ * I.cost p) :=
        le_min (hr i) (mul_nonneg hρ0 (I.cost_pos p).le)
      have hm1 := min_le_left (s.remaining i) (ρ * I.cost p)
      refine ⟨by linarith, by linarith, by ring, fun hpos => ?_⟩
      have hmin : min (s.remaining i) (ρ * I.cost p) = ρ * I.cost p := by
        rcases min_choice (s.remaining i) (ρ * I.cost p) with h | h
        · rw [h] at hpos; linarith
        · exact h
      have hk : (0 : ℝ) < (supporters I p).card := by
        exact_mod_cast (I.support_nonempty p).card_pos
      have hle : I.cost p ≤ (supporters I p).card * (ρ * I.cost p) := by
        refine hρsum.symm.le.trans ?_
        have := Finset.sum_le_card_nsmul (supporters I p)
          (fun j => min (s.remaining j) (ρ * I.cost p)) (ρ * I.cost p)
          (fun j _ => min_le_right _ _)
        simpa [nsmul_eq_mul] using this
      have : I.cost p / (supporters I p).card ≤ ρ * I.cost p := by
        rw [div_le_iff₀ hk]; linarith
      rw [hmin]; linarith
    · simp only [if_neg hi]
      exact ⟨hr i, le_rfl, trivial, fun _ => by linarith⟩
  · rw [hrem, hpaid]
    by_cases hi : i ∈ supporters I p
    · simp only [if_pos hi]
      exact ⟨le_rfl, hr i, by ring, fun h => absurd h (lt_irrefl 0)⟩
    · simp only [if_neg hi]
      exact ⟨hr i, le_rfl, trivial, fun _ => by linarith⟩

lemma run_inv (I : Instance n P) (s u : MESStyleState n P) (h : MESStyleRun I s u)
    (hr : ∀ i, 0 ≤ s.remaining i) (i : Fin n) :
    0 ≤ u.remaining i ∧ u.remaining i ≤ s.remaining i ∧
      u.paid i + u.remaining i = s.paid i + s.remaining i ∧
      (0 < u.remaining i →
        s.paid i - equalSplitPayment I s.processed i ≤ u.paid i - equalSplitPayment I u.processed i) := by
  induction h with
  | refl s => exact ⟨hr i, le_rfl, rfl, fun _ => le_rfl⟩
  | step s t u p hst hrest ih =>
    have ht := fun j => step_inv I p s t hst hr j
    obtain ⟨a1, a2, a3, a4⟩ := ih (fun j => (ht j).1)
    obtain ⟨b1, b2, b3, b4⟩ := ht i
    refine ⟨a1, a2.trans b2, a3.trans b3, fun hpos => ?_⟩
    have htpos : 0 < t.remaining i := lt_of_lt_of_le hpos a2
    exact (b4 htpos).trans (a4 hpos)

end MixedPB.MSInvLemma

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (hB : 0 ≤ B_MES) (P₀ : Finset P) (π : Fin n → ℝ)
    (h : IsMESStylePayment I B_MES P₀ π) (i : Fin n) :
    min (equalSplitPayment I P₀ i) (B_MES / n) ≤ π i := by
  obtain ⟨u, hrun, hproc, rfl⟩ := h
  have hr0 : ∀ j, 0 ≤ (mesStyleStart (P := P) B_MES : MESStyleState n P).remaining j :=
    fun j => div_nonneg hB (Nat.cast_nonneg n)
  obtain ⟨a1, -, a3, a4⟩ := MixedPB.MSInvLemma.run_inv I _ u hrun hr0 i
  simp only [mesStyleStart] at a3 a4
  rcases a1.lt_or_eq with hpos | hzero
  · have := a4 hpos
    rw [hproc] at this
    have h0 : equalSplitPayment I (∅ : Finset P) i = 0 := by simp [equalSplitPayment]
    rw [h0] at this
    exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by rw [← hzero] at a3; linarith)
