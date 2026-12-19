-- Prove2me | solution 1 for MixedPB.mes_style_payment_le_satisfaction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:28:57.329534+00:00
-- url     : https://prove2.me/submissions/9f85ecf8-a93d-48c4-98be-a5b12790653b

import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

open MixedPB

namespace MixedPB.MSLe

theorem sat_insert {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (i : Fin n) (S : Finset P) (p : P) (hp : p ∉ S) :
    costSatisfaction I i (insert p S) =
      costSatisfaction I i S + (if p ∈ I.approvals i then I.cost p else 0) := by
  unfold costSatisfaction costSet
  rw [← Finset.filter_mem_eq_inter, ← Finset.filter_mem_eq_inter, Finset.sum_filter,
    Finset.sum_filter, Finset.sum_insert hp, add_comm]

theorem run_inv {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (s u : MESStyleState n P) (h : MESStyleRun I s u)
    (h0 : ∀ i, 0 ≤ s.remaining i)
    (h1 : ∀ i, s.paid i ≤ costSatisfaction I i s.processed) :
    (∀ i, 0 ≤ u.remaining i) ∧ ∀ i, u.paid i ≤ costSatisfaction I i u.processed := by
  induction h with
  | refl s => exact ⟨h0, h1⟩
  | step s t u p hstep _ ih =>
    obtain ⟨hpS, hproc, hbr⟩ := hstep
    apply ih
    · rcases hbr with ⟨-, ρ, -, hrem, -⟩ | ⟨-, hrem, -⟩
      · intro i; rw [hrem]; simp only
        split_ifs
        · linarith [min_le_left (s.remaining i) (ρ * I.cost p)]
        · exact h0 i
      · intro i; rw [hrem]; simp only
        split_ifs
        · exact le_rfl
        · exact h0 i
    · intro i
      rw [hproc, sat_insert I i _ p hpS]
      have hsupp : i ∈ supporters I p ↔ p ∈ I.approvals i := by simp [supporters]
      rcases hbr with ⟨-, ρ, ⟨hρ, hsum⟩, -, hpaid⟩ | ⟨hlt, -, hpaid⟩
      · rw [hpaid]; simp only
        by_cases hi : i ∈ supporters I p
        · rw [if_pos hi, if_pos (hsupp.1 hi)]
          have hle : min (s.remaining i) (ρ * I.cost p) ≤ I.cost p := by
            exact le_of_le_of_eq
              (Finset.single_le_sum (f := fun j => min (s.remaining j) (ρ * I.cost p))
                (fun j _ => le_min (h0 j) (mul_nonneg hρ (I.cost_pos p).le)) hi) hsum
          linarith [h1 i]
        · rw [if_neg hi]
          have := h1 i
          split_ifs <;> linarith [(I.cost_pos p).le]
      · rw [hpaid]; simp only
        by_cases hi : i ∈ supporters I p
        · rw [if_pos hi, if_pos (hsupp.1 hi)]
          have hle : s.remaining i ≤ ∑ j ∈ supporters I p, s.remaining j :=
            Finset.single_le_sum (f := fun j => s.remaining j) (fun j _ => h0 j) hi
          linarith [h1 i]
        · rw [if_neg hi]
          have := h1 i
          split_ifs <;> linarith [(I.cost_pos p).le]

end MixedPB.MSLe

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (hB : 0 ≤ B_MES) (P₀ : Finset P) (π : Fin n → ℝ)
    (h : IsMESStylePayment I B_MES P₀ π) :
    ∀ i, π i ≤ costSatisfaction I i P₀ := by
  obtain ⟨u, hrun, hproc, hpaid⟩ := h
  have := MixedPB.MSLe.run_inv I _ u hrun
    (fun i => by simp only [mesStyleStart]; positivity)
    (fun i => by simp [mesStyleStart, costSatisfaction, costSet])
  intro i
  rw [← hpaid, ← hproc]
  exact this.2 i
