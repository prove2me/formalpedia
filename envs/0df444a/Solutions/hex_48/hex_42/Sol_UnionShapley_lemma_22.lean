-- Prove2me | solution 1 for UnionShapley.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:18:32.648046+00:00
-- url     : https://prove2.me/submissions/a133ec17-0efc-474d-96cf-81d8b3b88f5f

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

universe u

/-- Kępczyński–Skibski, Lemma 22. -/
theorem _root_.solution {α : Type u} [Fintype α] [DecidableEq α]
    (N Q S : Finset α) (hQN : Q ⊆ N) (hSN : S ⊆ N) :
    (∑ T ∈ (N \ S).powerset.filter (fun T => Q \ S ⊆ T),
      mergeWeight N.card S.card T.card) =
      1 / ((Q.card - (S ∩ Q).card + 1 : ℕ) : ℝ) := by
  set N' := N \ S
  set Q' := Q \ S
  have hQ'N' : Q' ⊆ N' := Finset.sdiff_subset_sdiff hQN Finset.Subset.rfl
  have hbij : ∑ T ∈ N'.powerset.filter (fun T => Q' ⊆ T), mergeWeight N.card S.card T.card =
      ∑ R ∈ (N' \ Q').powerset, mergeWeight N.card S.card (Q'.card + R.card) := by
    refine Finset.sum_bij (fun T _ => T \ Q') ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hT.1 Finset.Subset.rfl
    · intro T₁ hT₁ T₂ hT₂ hEq
      rw [Finset.mem_filter] at hT₁ hT₂
      rw [← Finset.sdiff_union_of_subset hT₁.2, ← Finset.sdiff_union_of_subset hT₂.2, hEq]
    · intro R hR
      rw [Finset.mem_powerset] at hR
      refine ⟨R ∪ Q', ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hQ'N', Finset.subset_union_right⟩
      · exact Finset.union_sdiff_cancel_right (Finset.sdiff_disjoint.mono_left hR)
    · intro T hT
      rw [Finset.mem_filter] at hT
      have hcard : T.card = Q'.card + (T \ Q').card := by
        rw [Finset.card_sdiff_of_subset hT.2]
        have := Finset.card_le_card hT.2
        omega
      rw [hcard]
  rw [hbij]
  have hQ'card : Q'.card = Q.card - (S ∩ Q).card := by
    simpa [Q'] using Finset.card_sdiff (s := S) (t := Q)
  set q := Q'.card + 1
  set m := (N' \ Q').card
  have hq : 1 ≤ q := Nat.succ_pos _
  have hN'card : N'.card = N.card - S.card := Finset.card_sdiff_of_subset hSN
  have hSNle : S.card ≤ N.card := Finset.card_le_card hSN
  have hQ'le : Q'.card ≤ N'.card := Finset.card_le_card hQ'N'
  have hm_eq : m = N'.card - Q'.card := Finset.card_sdiff_of_subset hQ'N'
  have hns : N.card - S.card + 1 = q + m := by omega
  have hgroup : ∑ R ∈ (N' \ Q').powerset, mergeWeight N.card S.card (Q'.card + R.card) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * mergeWeight N.card S.card (Q'.card + k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hfilt : (N' \ Q').powerset.filter (fun R => R.card = k) = (N' \ Q').powersetCard k := by
        ext R; simp [Finset.mem_powersetCard]
      rw [Finset.sum_congr rfl (fun R hR => by rw [(Finset.mem_filter.mp hR).2]),
          Finset.sum_const, nsmul_eq_mul, hfilt, Finset.card_powersetCard]
    · intro R hR
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hR))
  rw [hgroup, ← hQ'card]
  have hstick : ∀ r : ℕ, ∑ k ∈ Finset.range (r + 1), ((q - 1 + k).choose k : ℝ) = ((q + r).choose r : ℝ) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : q - 1 + (r + 1) = q + r := by omega
      rw [h1]
      exact_mod_cast (Nat.choose_succ_succ (q + r) r).symm
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * mergeWeight N.card S.card (Q'.card + k) =
        ((m.factorial * (q - 1).factorial : ℕ) : ℝ) / ((q + m).factorial : ℝ) * ((q - 1 + k).choose k : ℝ) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold mergeWeight
    have hsub1 : Q'.card + k = q - 1 + k := by omega
    have hsub2 : N.card - (Q'.card + k) - S.card = m - k := by omega
    rw [hsub2, hsub1, hns]
    have hnat1 : m.choose k * k.factorial * (m - k).factorial = m.factorial :=
      Nat.choose_mul_factorial_mul_factorial hkm
    have hnat2 : (q - 1 + k).choose k * k.factorial * (q - 1).factorial = (q - 1 + k).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k (q - 1))
      simpa [Nat.add_sub_cancel] using this
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hqm0 : ((q + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hr1 : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast hnat1
    have hr2 : ((q - 1 + k).choose k : ℝ) * (k.factorial : ℝ) * ((q - 1).factorial : ℝ) = ((q - 1 + k).factorial : ℝ) := by
      exact_mod_cast hnat2
    push_cast
    field_simp [hqm0]
    have hmul : (m.choose k : ℝ) * ((q - 1 + k).factorial : ℝ) * ((m - k).factorial : ℝ) * (k.factorial : ℝ) =
        (m.factorial : ℝ) * ((q - 1).factorial : ℝ) * ((q - 1 + k).choose k : ℝ) * (k.factorial : ℝ) := by
      calc (m.choose k : ℝ) * ((q - 1 + k).factorial : ℝ) * ((m - k).factorial : ℝ) * (k.factorial : ℝ)
          = ((m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ)) * ((q - 1 + k).factorial : ℝ) := by ring
        _ = (m.factorial : ℝ) * (((q - 1 + k).choose k : ℝ) * (k.factorial : ℝ) * ((q - 1).factorial : ℝ)) := by rw [hr1, hr2]
        _ = (m.factorial : ℝ) * ((q - 1).factorial : ℝ) * ((q - 1 + k).choose k : ℝ) * (k.factorial : ℝ) := by ring
    exact mul_right_cancel₀ hk0 hmul
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hstick m]
  have hnat3 : (q + m).choose m * m.factorial * q.factorial = (q + m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m q)
    simpa [Nat.add_sub_cancel] using this
  have hr3 : ((q + m).choose m : ℝ) * (m.factorial : ℝ) * (q.factorial : ℝ) = ((q + m).factorial : ℝ) := by
    exact_mod_cast hnat3
  have hqfac : (q.factorial : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : q ≠ 0)).symm
  have hqm0 : ((q + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  show ((m.factorial * (q - 1).factorial : ℕ) : ℝ) / ((q + m).factorial : ℝ) * ((q + m).choose m : ℝ) = 1 / (q : ℝ)
  push_cast
  field_simp [hqm0, hq0]
  rw [← hr3, hqfac]
  ring

end UnionShapley

