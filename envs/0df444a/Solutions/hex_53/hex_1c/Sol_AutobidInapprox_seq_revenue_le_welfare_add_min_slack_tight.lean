-- Prove2me | solution 1 for AutobidInapprox.seq_revenue_le_welfare_add_min_slack_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:28:08.381237+00:00
-- url     : https://prove2.me/submissions/6b5e0ef1-3938-4b89-8755-584e952f23e6

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

private lemma ho_eq {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) (c : ℝ) (h0 : 0 ≤ c) (hle : ∀ i', i' ≠ i → I.bid m i' j ≤ c)
    (hex : ∃ i', i' ≠ i ∧ I.bid m i' j = c) : I.highestOther m i j = c := by
  unfold Instance.highestOther
  obtain ⟨i', hne, heq⟩ := hex
  exact le_antisymm ((Finset.fold_max_le _).2 ⟨h0, fun k hk => hle k (Finset.ne_of_mem_erase hk)⟩)
    ((Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, heq.ge⟩))

theorem solution (M β : ℝ) (hM : 2 < M) (hβ : 0 < β) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 3) (Fin 2)) (m : ℕ → Fin 3 → ℝ) (x : ℕ → Fin 3 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T β m x ∧
      I.seqRevenue T m x = I.seqWelfare T x +
        ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) ∧
      I.seqRevenue T m x < I.seqWelfare T x + Fintype.card (Fin 3) * β ∧
      I.seqRevenue T m x < I.M * I.seqWelfare T x := by
  have hM0 : 0 < M := by linarith
  let I : Instance (Fin 3) (Fin 2) :=
    { val := ![![β / M, 0], ![0, β], ![β, 2 * β]], M := M, reserve := fun _ => 0,
      signal := fun _ _ => 0 }
  let m0 : Fin 3 → ℝ := ![M, 2, 1]
  let x0 : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![0, 0]]
  have hMb : M * (β / M) = β := by field_simp
  have hA : I.highestOther m0 0 0 = β := by
    refine ho_eq I m0 0 0 β hβ.le (fun i' _ => ?_) ⟨2, by decide, by simp [Instance.bid, m0, I]⟩
    fin_cases i' <;> simp [Instance.bid, m0, I, hMb] <;> linarith
  have hC : I.highestOther m0 1 1 = 2 * β := by
    refine ho_eq I m0 1 1 (2 * β) (by linarith) (fun i' _ => ?_)
      ⟨2, by decide, by simp [Instance.bid, m0, I]⟩
    fin_cases i' <;> simp [Instance.bid, m0, I] <;> linarith
  have hcard : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  have havg : ∀ c : ℝ, (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, c = c := fun c => by
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp
  have hrevA : ∑ j, x0 0 j * I.highestOther m0 0 j = β := by
    simp only [Fin.sum_univ_two]; rw [hA]; simp [x0]
  have hrevC : ∑ j, x0 1 j * I.highestOther m0 1 j = 2 * β := by
    simp only [Fin.sum_univ_two]; rw [hC]; simp [x0]
  have hrevB : ∑ j, x0 2 j * I.highestOther m0 2 j = 0 := by
    simp [Fin.sum_univ_two, x0]
  have hwA : ∑ j, x0 0 j * I.val 0 j = β / M := by simp [Fin.sum_univ_two, x0, I]
  have hwC : ∑ j, x0 1 j * I.val 1 j = β := by simp [Fin.sum_univ_two, x0, I]
  have hwB : ∑ j, x0 2 j * I.val 2 j = 0 := by simp [Fin.sum_univ_two, x0]
  have hRev : I.seqRevenue T (fun _ => m0) (fun _ => x0) = 3 * β := by
    unfold Instance.seqRevenue
    rw [havg, Fin.sum_univ_three, hrevA, hrevC, hrevB]; ring
  have hWel : I.seqWelfare T (fun _ => x0) = β / M + β := by
    unfold Instance.seqWelfare
    rw [havg, Fin.sum_univ_three, hwA, hwC, hwB]; ring
  have hseq : I.IsSecondPriceSeq T β (fun _ => m0) (fun _ => x0) := by
    refine ⟨hT, fun t _ => ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
    · intro i; fin_cases i <;> simp [m0, I] <;> linarith
    · intro i j; fin_cases i <;> fin_cases j <;> simp [x0]
    · intro i j hx i'
      fin_cases i <;> fin_cases j <;> simp [x0] at hx <;> fin_cases i' <;>
        simp [Instance.bid, m0, I, hMb] <;> linarith
    · intro j; fin_cases j <;> simp [x0, Fin.sum_univ_three]
    · show (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, ∑ j, x0 i j * I.val i j ≥
        (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, ∑ j, x0 i j * I.highestOther m0 i j - β
      rw [havg, havg]
      have hbM : 0 ≤ β / M := by positivity
      fin_cases i
      · show ∑ j, x0 0 j * I.val 0 j ≥ ∑ j, x0 0 j * I.highestOther m0 0 j - β
        rw [hwA, hrevA]; linarith
      · show ∑ j, x0 1 j * I.val 1 j ≥ ∑ j, x0 1 j * I.highestOther m0 1 j - β
        rw [hwC, hrevC]; linarith
      · show ∑ j, x0 2 j * I.val 2 j ≥ ∑ j, x0 2 j * I.highestOther m0 2 j - β
        rw [hwB, hrevB]; linarith
  refine ⟨I, fun _ => m0, fun _ => x0, rfl, ⟨?_, by show (1 : ℝ) ≤ M; linarith,
    fun _ => le_rfl, fun _ _ => le_rfl⟩, ⟨fun _ => rfl, fun _ _ => rfl⟩, hseq, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> first | positivity | linarith
  · rw [hRev, hWel]
    show 3 * β = β / M + β + ∑ i, min β ((M - 1) *
      ((1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, ∑ j, x0 i j * I.val i j))
    simp only [havg]
    rw [Fin.sum_univ_three, hwA, hwC, hwB]
    have e1 : (M - 1) * (β / M) ≤ β := by
      rw [mul_div_assoc', div_le_iff₀ hM0]; nlinarith
    have e2 : β ≤ (M - 1) * β := by nlinarith
    rw [min_eq_right e1, min_eq_left e2, mul_zero, min_eq_right hβ.le]
    field_simp; ring
  · rw [hRev, hWel]; simp; have : 0 < β / M := by positivity
    linarith
  · rw [hRev, hWel]
    show 3 * β < M * (β / M + β)
    rw [mul_add, hMb]; nlinarith
