-- Prove2me | solution 1 for AutobidInapprox.label_gadget_approx_high_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:19:40.627538+00:00
-- url     : https://prove2.me/submissions/c1d341b6-7251-43b4-9b84-a113d76af8ba

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem lgh_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c := by
  classical
  exact (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem lgh_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j := by
  classical
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem lgh_val_none (M K : ℝ) (σ : Fin 2) : (labelGadget (Fin 2) 1 M K).val σ none = K := by
  simp [labelGadget]

theorem lgh_val_self (M K : ℝ) (σ : Fin 2) :
    (labelGadget (Fin 2) 1 M K).val σ (some σ) = M := by
  simp [labelGadget]

theorem lgh_val_ne (M K : ℝ) {σ σ' : Fin 2} (h : σ ≠ σ') :
    (labelGadget (Fin 2) 1 M K).val σ (some σ') = 1 := by
  simp [labelGadget, h]

theorem lgh_bid (M K : ℝ) (m : Fin 2 → ℝ) (σ : Fin 2) (j : Option (Fin 2)) :
    (labelGadget (Fin 2) 1 M K).bid m σ j = m σ * (labelGadget (Fin 2) 1 M K).val σ j := rfl

theorem lgh_sum (f : Option (Fin 2) → ℝ) :
    ∑ j, f j = f none + f (some 0) + f (some 1) := by
  rw [Fintype.sum_option, Fin.sum_univ_two]; ring

noncomputable def lghx : Fin 2 → Option (Fin 2) → ℝ :=
  ![fun j => match j with | none => 1 | some σ => if σ = 0 then 1 else 0,
    fun j => match j with | none => 0 | some σ => if σ = 1 then 1 else 0]

theorem lgh_eq (β M K h : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hM : 1 ≤ M) (hK : 0 < K)
    (hh1 : 1 ≤ h) (hhM : h ≤ M) (hlo : 1 - β ≤ h) (hhi : (1 - β) * h ≤ M)
    (hpace0 : K + M ≤ (1 + β) * (K + 1)) (hRoS0 : (1 - β) * (K + 1) ≤ K + M)
    (hpace1 : M ≤ (1 + β) * h) :
    (labelGadget (Fin 2) 1 M K).IsApproxEquilibrium β ![h, 1] lghx := by
  have hIM : (labelGadget (Fin 2) 1 M K).M = M := rfl
  have b01 := lgh_val_ne M K (by decide : (0 : Fin 2) ≠ 1)
  have b10 := lgh_val_ne M K (by decide : (1 : Fin 2) ≠ 0)
  have s0 := lgh_val_self M K 0
  have s1 := lgh_val_self M K 1
  have n0 := lgh_val_none M K 0
  have n1 := lgh_val_none M K 1
  -- highest other bids
  have ho0n : (labelGadget (Fin 2) 1 M K).highestOther ![h, 1] 0 none = K := by
    apply le_antisymm
    · apply lgh_ho_le _ _ 0 none hK.le
      intro i' hi'
      fin_cases i'
      · exact absurd rfl hi'
      · rw [lgh_bid]; simp [n1]
    · have := lgh_bid_le_ho (labelGadget (Fin 2) 1 M K) ![h, 1] (i := (0 : Fin 2)) (i' := 1) (by decide) none
      rw [lgh_bid] at this; simpa [n1] using this
  have ho00 : (labelGadget (Fin 2) 1 M K).highestOther ![h, 1] 0 (some 0) = 1 := by
    apply le_antisymm
    · apply lgh_ho_le _ _ 0 (some 0) (by norm_num)
      intro i' hi'
      fin_cases i'
      · exact absurd rfl hi'
      · rw [lgh_bid]; simp [b10]
    · have := lgh_bid_le_ho (labelGadget (Fin 2) 1 M K) ![h, 1] (i := (0 : Fin 2)) (i' := 1) (by decide) (some 0)
      rw [lgh_bid] at this; simpa [b10] using this
  have ho11 : (labelGadget (Fin 2) 1 M K).highestOther ![h, 1] 1 (some 1) ≤ h := by
    apply lgh_ho_le _ _ 1 (some 1) (by linarith)
    intro i' hi'
    fin_cases i'
    · rw [lgh_bid]; simp [b01]
    · exact absurd rfl hi'
  have ho11' : h ≤ (labelGadget (Fin 2) 1 M K).highestOther ![h, 1] 1 (some 1) := by
    have := lgh_bid_le_ho (labelGadget (Fin 2) 1 M K) ![h, 1] (i := (1 : Fin 2)) (i' := 0) (by decide) (some 1)
    rw [lgh_bid] at this; simpa [b01] using this
  have pay0 : ∑ j, lghx 0 j * (labelGadget (Fin 2) 1 M K).highestOther ![h, 1] 0 j = K + 1 := by
    rw [lgh_sum]; simp [lghx, ho0n, ho00]
  have val0 : ∑ j, lghx 0 j * (labelGadget (Fin 2) 1 M K).val 0 j = K + M := by
    rw [lgh_sum]; simp [lghx, n0, s0]
  have pay1 : ∑ j, lghx 1 j * (labelGadget (Fin 2) 1 M K).highestOther ![h, 1] 1 j =
      (labelGadget (Fin 2) 1 M K).highestOther ![h, 1] 1 (some 1) := by
    rw [lgh_sum]; simp [lghx]
  have val1 : ∑ j, lghx 1 j * (labelGadget (Fin 2) 1 M K).val 1 j = M := by
    rw [lgh_sum]; simp [lghx, s1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hIM] <;> (try constructor) <;> linarith
  · intro i j
    fin_cases i <;> cases j with
    | none => simp [lghx]
    | some σ => fin_cases σ <;> simp [lghx]
  · intro i j hx i'
    rw [lgh_bid, lgh_bid]
    rcases j with _ | σ <;> fin_cases i <;> (try fin_cases σ) <;> simp [lghx] at hx <;>
      fin_cases i' <;> simp [n0, n1, s0, s1, b01, b10] <;>
      nlinarith [mul_nonneg hβ0 hK.le, mul_nonneg hβ0 (by linarith : (0:ℝ) ≤ h),
        mul_nonneg hβ0 (by linarith : (0:ℝ) ≤ M), hlo, hhi, hM, hh1]
  · intro j
    cases j with
    | none => simp [lghx, Fin.sum_univ_two]
    | some σ => fin_cases σ <;> simp [lghx, Fin.sum_univ_two]
  · intro i
    fin_cases i
    · show (1 - β) * ∑ j, lghx 0 j * (labelGadget (Fin 2) 1 M K).highestOther ![h, 1] 0 j ≤ ∑ j, lghx 0 j * (labelGadget (Fin 2) 1 M K).val 0 j
      rw [pay0, val0]; exact hRoS0
    · show (1 - β) * ∑ j, lghx 1 j * (labelGadget (Fin 2) 1 M K).highestOther ![h, 1] 1 j ≤ ∑ j, lghx 1 j * (labelGadget (Fin 2) 1 M K).val 1 j
      rw [pay1, val1]
      nlinarith [mul_le_mul_of_nonneg_left ho11 (by linarith : (0:ℝ) ≤ 1 - β)]
  · intro i _
    fin_cases i
    · show ∑ j, lghx 0 j * (labelGadget (Fin 2) 1 M K).val 0 j ≤ (1 + β) * ∑ j, lghx 0 j * (labelGadget (Fin 2) 1 M K).highestOther ![h, 1] 0 j
      rw [pay0, val0]; exact hpace0
    · show ∑ j, lghx 1 j * (labelGadget (Fin 2) 1 M K).val 1 j ≤ (1 + β) * ∑ j, lghx 1 j * (labelGadget (Fin 2) 1 M K).highestOther ![h, 1] 1 j
      rw [pay1, val1]
      nlinarith [mul_le_mul_of_nonneg_left ho11' (by linarith : (0:ℝ) ≤ 1 + β)]

theorem solution (β M K : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hM : 1 + β ≤ M) (hK : 0 < K) (hKM : M - 1 ≤ β * (K + 1)) :
    ∃ x : Fin 2 → Option (Fin 2) → ℝ, (labelGadget (Fin 2) 1 M K).IsApproxEquilibrium β
        ![M / (1 + β), 1] x ∧ x 0 none = 1 := by
  have hb : 0 < 1 + β := by linarith
  have hh : (1 + β) * (M / (1 + β)) = M := by field_simp
  have hh1 : 1 ≤ M / (1 + β) := by rw [le_div_iff₀ hb]; linarith
  have hhM : M / (1 + β) ≤ M := by
    rw [div_le_iff₀ hb]; nlinarith
  refine ⟨lghx, lgh_eq β M K _ hβ0 hβ1 (by linarith) hK hh1 hhM (by nlinarith) (by nlinarith)
    (by nlinarith) (by nlinarith) hh.ge, by simp [lghx]⟩
