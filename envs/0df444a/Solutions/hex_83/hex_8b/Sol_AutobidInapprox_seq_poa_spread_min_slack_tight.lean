-- Prove2me | solution 1 for AutobidInapprox.seq_poa_spread_min_slack_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:37:51.850221+00:00
-- url     : https://prove2.me/submissions/eb44dac2-a4f6-4896-91bd-5d6f69b91399

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M κ β : ℝ) (hκ : 1 ≤ κ) (hκM : κ ≤ M) (hβ0 : 0 ≤ β) (hβM : β ≤ 1 - 1 / κ)
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T β m x ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ κ * I.val i j) ∧
      I.seqWelfare T x = 1 - β ∧ I.optAllocWelfare = 2 - β - 1 / κ ∧
      κ * I.optAllocWelfare =
        (2 * κ - 1) * I.seqWelfare T x + (κ - 1) *
          ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) := by
  have hM : 1 ≤ κ := hκ
  have hM0 : 0 < κ := by linarith
  have hMi : κ * (1 / κ) = 1 := by field_simp
  have hiM : 1 / κ ≤ 1 := by rw [div_le_one hM0]; exact hM
  have hc0 : 0 ≤ 1 - β - 1 / κ := by linarith
  have hMi' : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hM0.ne'
  have hiM' : κ⁻¹ ≤ 1 := by rw [← one_div]; exact hiM
  have hc0' : 0 ≤ 1 - β - κ⁻¹ := by rw [← one_div]; exact hc0
  let I : Instance (Fin 2) (Fin 2) :=
    { val := ![![1 / κ, 1 - β - 1 / κ], ![1, 0]], M := M, reserve := fun _ => 0,
      signal := fun _ _ => 0 }
  let m0 : Fin 2 → ℝ := ![κ, 1]
  let x0 : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  have hho : ∀ i j, I.highestOther m0 i j = max (I.bid m0 (1 - i) j) 0 := by
    intro i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m0 i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m0 i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have h00 : I.highestOther m0 0 0 = 1 := by
    rw [hho]; simp [Instance.bid, m0, I]
  have h01 : I.highestOther m0 0 1 = 0 := by
    rw [hho]; simp [Instance.bid, m0, I]
  have hcard : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have havg : ∀ c : ℝ, (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, c = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp
  have hW : I.seqWelfare T (fun _ => x0) = 1 - β := by
    unfold Instance.seqWelfare
    rw [havg]; simp [Fin.sum_univ_two, x0, I]
  have hO : I.optAllocWelfare = 2 - β - 1 / κ := by
    have hbd : ∀ y : Fin 2 → Fin 2 → ℝ, IsAllocation y → I.welfare y ≤ 2 - β - 1 / κ := by
      intro y hy
      obtain ⟨hy01, hy1⟩ := hy
      have h0 := hy1 0; have h1 := hy1 1
      simp only [Fin.sum_univ_two] at h0 h1
      simp only [Instance.welfare, Fin.sum_univ_two, I]
      simp
      have e1 : 0 ≤ (1 - κ⁻¹) * y 0 0 := mul_nonneg (by linarith) (hy01 0 0).1
      have e2 : 0 ≤ (1 - β - κ⁻¹) * (1 - y 0 1) := mul_nonneg hc0' (by linarith [(hy01 0 1).2])
      nlinarith [(hy01 1 1).1]
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨x0, ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [x0],
          fun j => by fin_cases j <;> simp [x0, Fin.sum_univ_two]⟩, rfl⟩⟩
      · rintro w ⟨y, hy, rfl⟩; exact hbd y hy
    · apply le_csSup
      · exact ⟨2 - β - 1 / κ, by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩
      · refine ⟨![![0, 1], ![1, 0]], ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
          fun j => by fin_cases j <;> simp [Fin.sum_univ_two]⟩, ?_⟩
        simp [Instance.welfare, Fin.sum_univ_two, I]; ring
  have hseq : I.IsSecondPriceSeq T β (fun _ => m0) (fun _ => x0) := by
    refine ⟨hT, fun t _ => ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
    · intro i; fin_cases i <;> simp [m0, I] <;> (try constructor) <;> linarith
    · intro i j; fin_cases i <;> fin_cases j <;> simp [x0]
    · intro i j hx i'
      fin_cases i <;> fin_cases j <;> simp [x0] at hx <;> fin_cases i' <;>
        simp [Instance.bid, m0, I, hMi'] <;> nlinarith
    · intro j; fin_cases j <;> simp [x0, Fin.sum_univ_two]
    · show (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, ∑ j, x0 i j * I.val i j ≥
        (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, ∑ j, x0 i j * I.highestOther m0 i j - β
      rw [havg, havg]
      have hr0 : ∑ j, x0 0 j * I.val 0 j ≥ ∑ j, x0 0 j * I.highestOther m0 0 j - β := by
        simp only [Fin.sum_univ_two]; rw [h00, h01]; simp [x0, I]
      have hr1 : ∑ j, x0 1 j * I.val 1 j ≥ ∑ j, x0 1 j * I.highestOther m0 1 j - β := by
        simp [Fin.sum_univ_two, x0]; linarith
      fin_cases i
      · exact hr0
      · exact hr1
  refine ⟨I, fun _ => m0, fun _ => x0, rfl, ⟨?_, le_trans hκ hκM, fun _ => le_rfl, fun _ _ => le_rfl⟩,
    ⟨fun _ => rfl, fun _ _ => rfl⟩, hseq, ?_, ?_, hW, hO, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> linarith
  · intro _ _ i i'; fin_cases i <;> fin_cases i' <;> simp [m0] <;> nlinarith
  · intro i i' j hp
    have hk' : 0 ≤ κ - 1 := by linarith
    fin_cases i <;> fin_cases j <;> simp [I] at hp ⊢ <;> fin_cases i' <;> simp <;> nlinarith
  rw [hO, hW]
  show κ * (2 - β - 1 / κ) = (2 * κ - 1) * (1 - β) + (κ - 1) *
    ∑ i, min β ((M - 1) * ((1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, ∑ j, x0 i j * I.val i j))
  simp only [havg]
  have w0 : ∑ j, x0 0 j * I.val 0 j = 1 - β := by simp [Fin.sum_univ_two, x0, I]
  have w1 : ∑ j, x0 1 j * I.val 1 j = 0 := by simp [Fin.sum_univ_two, x0]
  rw [Fin.sum_univ_two, w0, w1, mul_zero, min_eq_right hβ0]
  have e : β ≤ (M - 1) * (1 - β) := by
    have : β * κ ≤ κ - 1 := by
      have := mul_le_mul_of_nonneg_right hβM (by linarith : (0 : ℝ) ≤ κ)
      rw [sub_mul, one_div, inv_mul_cancel₀ (by linarith : κ ≠ 0)] at this; linarith
    have h1b : 0 ≤ 1 - β := by
      have : 1 / κ ≥ 0 := by positivity
      linarith
    nlinarith
  rw [min_eq_left e]
  field_simp; ring
