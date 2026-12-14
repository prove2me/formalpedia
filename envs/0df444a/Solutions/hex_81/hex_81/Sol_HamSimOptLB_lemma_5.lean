-- Prove2me | solution 1 for HamSimOptLB.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:59.738977+00:00
-- url     : https://prove2.me/submissions/8cdaf212-9c7a-477c-b8eb-aa1896da5865

import Mathlib
import Definitions.hex_71.hex_61.Def_HamSimOptLB_Basic

open HamSimOptLB

private lemma tailMass_step {L : ℕ} (a : Fin L → ℝ) (i : Fin L) :
    tailMass a i.val = a i + tailMass a (i.val + 1) := by
  have hs : Finset.univ.filter (fun j : Fin L => i.val ≤ j.val) =
      insert i (Finset.univ.filter (fun j : Fin L => i.val + 1 ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold tailMass
  rw [hs, Finset.sum_insert (by simp)]

theorem solution (L : ℕ) (a : Fin L → ℝ) (ha : Antitone a) (hpos : ∀ i, 0 < a i)
    (ϵ : ℝ) (hϵ : 0 < ϵ) (Kstar : ℕ) (hK : IsSplitArgmin a ϵ Kstar) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin L => Kstar ≤ i.val), a i ^ 2 ≤ ϵ) ∧
      ∀ i : Fin L, i.val + 1 = Kstar → ϵ ≤ a i ^ 2 + 2 * a i * tailMass a Kstar := by
  have cmp (k : ℕ) (hk : k ≤ L) :
      (Kstar : ℝ) * ϵ + tailMass a Kstar ^ 2 ≤ (k : ℝ) * ϵ + tailMass a k ^ 2 := by
    simpa only [add_mul, div_mul_cancel₀ _ hϵ.ne'] using
      mul_le_mul_of_nonneg_right (hK.2 k hk) hϵ.le
  constructor
  · by_cases hk : Kstar < L
    · let i : Fin L := ⟨Kstar, hk⟩
      have hstep : tailMass a Kstar = a i + tailMass a (Kstar + 1) := tailMass_step a i
      have hnext := cmp (Kstar + 1) hk
      rw [Nat.cast_succ, hstep] at hnext
      have hmass : 0 ≤ tailMass a (Kstar + 1) :=
        Finset.sum_nonneg fun j _ => (hpos j).le
      calc
        _ ≤ a i * tailMass a Kstar := by
          rw [tailMass, Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (ha (show i ≤ j from
            (Finset.mem_filter.mp hj).2)) (hpos j).le
        _ ≤ ϵ := by
          rw [hstep]
          linarith only [hnext, mul_nonneg (hpos i).le hmass]
    · have hempty : Finset.univ.filter (fun i : Fin L => Kstar ≤ i.val) = ∅ := by
        ext i
        simp [show ¬ Kstar ≤ i.val by omega]
      rw [hempty, Finset.sum_empty]
      exact hϵ.le
  · rintro i rfl
    have hprev := cmp i.val i.isLt.le
    rw [Nat.cast_succ, tailMass_step a i] at hprev
    linarith only [hprev]
