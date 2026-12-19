-- Prove2me | solution 1 for AutobidInapprox.nand_gadget_high_approx_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:34:53.654986+00:00
-- url     : https://prove2.me/submissions/74add480-5b9e-40cd-a99f-2122db684f49

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem nas_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c := by
  classical
  exact (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem nas_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j := by
  classical
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem nas_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)


noncomputable def nasV (ε M : ℝ) : Fin 5 → Fin 4 → ℝ :=
  ![![1 / 2 + ε, 1 / 2 + ε, 1, 1 / (2 * M)], ![1 / (2 * M), 0, 0, 0], ![0, 1 / (2 * M), 0, 0],
    ![0, 0, 1 + 3 * ε, 0], ![0, 0, 0, 1 / 2]]

noncomputable def nasI (ε M : ℝ) : Instance (Fin 5) (Fin 4) := ⟨nasV ε M, M, fun _ => 0, fun _ _ => 0⟩

noncomputable def nasm (M : ℝ) : Fin 5 → ℝ := ![M, M, M, 1, 1]

noncomputable def nasx : Fin 5 → Fin 4 → ℝ :=
  ![![1, 1, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1]]

theorem nas_bid (ε M : ℝ) (i : Fin 5) (j : Fin 4) :
    (nasI ε M).bid (nasm M) i j = nasm M i * nasV ε M i j := rfl

theorem nas_p00 (ε M : ℝ) (hM : 0 < M) : (nasI ε M).highestOther (nasm M) 0 0 = 1 / 2 := by
  have hMne : M ≠ 0 := hM.ne'
  apply le_antisymm
  · apply nas_ho_le _ _ 0 0 (by norm_num)
    intro i' hi'
    fin_cases i'
    · exact absurd rfl hi'
    all_goals (simp only [nas_bid]; simp [nasm, nasV, hMne])
  · have := nas_bid_le_ho (nasI ε M) (nasm M) (i := 0) (i' := 1) (by decide) 0
    simp only [nas_bid] at this ⊢; simpa [nasm, nasV, hMne] using this

theorem nas_p01 (ε M : ℝ) (hM : 0 < M) : (nasI ε M).highestOther (nasm M) 0 1 = 1 / 2 := by
  have hMne : M ≠ 0 := hM.ne'
  apply le_antisymm
  · apply nas_ho_le _ _ 0 1 (by norm_num)
    intro i' hi'
    fin_cases i'
    · exact absurd rfl hi'
    all_goals (simp only [nas_bid]; simp [nasm, nasV, hMne])
  · have := nas_bid_le_ho (nasI ε M) (nasm M) (i := 0) (i' := 2) (by decide) 1
    simp only [nas_bid] at this ⊢; simpa [nasm, nasV, hMne] using this

theorem nas_p02 (ε M : ℝ) (hε : 0 < ε) :
    (nasI ε M).highestOther (nasm M) 0 2 = 1 + 3 * ε := by
  apply le_antisymm
  · apply nas_ho_le _ _ 0 2 (by linarith)
    intro i' hi'
    fin_cases i'
    · exact absurd rfl hi'
    all_goals (simp only [nas_bid]; simp [nasm, nasV]); try linarith
  · have := nas_bid_le_ho (nasI ε M) (nasm M) (i := 0) (i' := 3) (by decide) 2
    simp only [nas_bid] at this ⊢; simpa [nasm, nasV] using this

theorem nas_p03 (ε M : ℝ) : 1 / 2 ≤ (nasI ε M).highestOther (nasm M) 0 3 := by
  have := nas_bid_le_ho (nasI ε M) (nasm M) (i := 0) (i' := 4) (by decide) 3
  simp only [nas_bid] at this ⊢; simpa [nasm, nasV] using this

theorem nas_p43 (ε M : ℝ) (hM : 0 < M) : (nasI ε M).highestOther (nasm M) 4 3 = 1 / 2 := by
  have hMne : M ≠ 0 := hM.ne'
  apply le_antisymm
  · apply nas_ho_le _ _ 4 3 (by norm_num)
    intro i' hi'
    fin_cases i'
    · (simp only [nas_bid]; simp [nasm, nasV, hMne])
    · (simp only [nas_bid]; simp [nasm, nasV])
    · (simp only [nas_bid]; simp [nasm, nasV])
    · (simp only [nas_bid]; simp [nasm, nasV])
    · exact absurd rfl hi'
  · have := nas_bid_le_ho (nasI ε M) (nasm M) (i := 4) (i' := 0) (by decide) 3
    simp only [nas_bid] at this ⊢; simpa [nasm, nasV, hMne] using this

theorem nas_top (ε M β : ℝ) (hε : 0 < ε) (hM : 1 + 3 * ε < M) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) :
    ∀ i j, 0 < nasx i j → ∀ i', (1 - β) * (nasI ε M).bid (nasm M) i' j ≤
      (nasI ε M).bid (nasm M) i j := by
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 0 := hMpos.ne'
  have hA : 0 < M * (2⁻¹ + ε) := by positivity
  have hMε : 0 < M * ε := mul_pos hMpos hε
  have t01 : ∀ (j : Fin 4) i', (j = 0 ∨ j = 1) →
      (1 - β) * (nasI ε M).bid (nasm M) i' j ≤ (nasI ε M).bid (nasm M) 0 j := by
    intro j i' hj
    rcases hj with rfl | rfl <;> fin_cases i' <;> (simp only [nas_bid]; simp [nasm, nasV, hMne]) <;>
      nlinarith only [mul_nonneg hβ0 hA.le, hβ0, hβ1, hM, hMε, hε]
  have t2 : ∀ i', (1 - β) * (nasI ε M).bid (nasm M) i' 2 ≤ (nasI ε M).bid (nasm M) 0 2 := by
    intro i'
    fin_cases i' <;> (simp only [nas_bid]; simp [nasm, nasV, hMne]) <;>
      nlinarith only [mul_nonneg hβ0 hMpos.le, hβ0, hβ1, hM, hε, mul_nonneg hβ0 hε.le]
  have t3 : ∀ i', (1 - β) * (nasI ε M).bid (nasm M) i' 3 ≤ (nasI ε M).bid (nasm M) 4 3 := by
    intro i'
    fin_cases i' <;> (simp only [nas_bid]; simp [nasm, nasV, hMne]) <;> nlinarith only [hβ0, hβ1]
  intro i j hx
  fin_cases i <;> fin_cases j <;> simp [nasx] at hx
  · exact fun i' => t01 0 i' (Or.inl rfl)
  · exact fun i' => t01 1 i' (Or.inr rfl)
  · exact t2
  · exact t3

theorem nas_eq (ε M β : ℝ) (hε : 0 < ε) (hM : 1 + 3 * ε < M) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (hkey : (1 - β) * (2 + 3 * ε) = 2 + 2 * ε) :
    (nasI ε M).IsApproxEquilibrium β (nasm M) nasx := by
  have hMpos : 0 < M := by linarith
  have p00 := nas_p00 ε M hMpos
  have p01 := nas_p01 ε M hMpos
  have p02 := nas_p02 ε M hε
  have p43 := nas_p43 ε M hMpos
  refine ⟨?_, ?_, nas_top ε M β hε hM hβ0 hβ1, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [nasm, nasI] <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [nasx]
  · intro j; fin_cases j <;> simp [nasx, Fin.sum_univ_five]
  · intro i
    fin_cases i
    · show (1 - β) * ∑ j, nasx 0 j * (nasI ε M).highestOther (nasm M) 0 j ≤
        ∑ j, nasx 0 j * (nasI ε M).val 0 j
      rw [Fin.sum_univ_four, Fin.sum_univ_four, p00, p01, p02]
      simp [nasx, nasV, nasI]
      nlinarith only [hkey]
    all_goals try (simp [Fin.sum_univ_four, nasx]; done)
    show (1 - β) * ∑ j, nasx 4 j * (nasI ε M).highestOther (nasm M) 4 j ≤
      ∑ j, nasx 4 j * (nasI ε M).val 4 j
    rw [Fin.sum_univ_four, Fin.sum_univ_four, p43]
    simp [nasx, nasV, nasI]
    nlinarith only [hβ0]
  · intro i hi
    fin_cases i
    · exact absurd (show nasm M 0 = (nasI ε M).M from rfl) hi
    · exact absurd (show nasm M 1 = (nasI ε M).M from rfl) hi
    · exact absurd (show nasm M 2 = (nasI ε M).M from rfl) hi
    · simp [Fin.sum_univ_four, nasx]
    · show ∑ j, nasx 4 j * (nasI ε M).val 4 j ≤
        (1 + β) * ∑ j, nasx 4 j * (nasI ε M).highestOther (nasm M) 4 j
      rw [Fin.sum_univ_four, Fin.sum_univ_four, p43]
      simp [nasx, nasV, nasI]
      nlinarith only [hβ0]

theorem solution (ε M : ℝ) (hε : 0 < ε)
    (hM : 1 + 3 * ε < (1 - ε / (2 + 3 * ε)) ^ 4 * M) :
    ∃ (I : Instance (Fin 5) (Fin 4)) (m : Fin 5 → ℝ) (x : Fin 5 → Fin 4 → ℝ),
      I.M = M ∧ I.val 0 0 = 1 / 2 + ε ∧ I.val 0 1 = 1 / 2 + ε ∧ I.val 0 2 = 1 ∧
      I.val 0 3 = 1 / (2 * I.M) ∧
      I.IsApproxEquilibrium (ε / (2 + 3 * ε)) m x ∧
      I.highestOther m 0 0 = 1 / 2 ∧ I.highestOther m 0 1 = 1 / 2 ∧
      1 + 3 * ε ≤ I.highestOther m 0 2 ∧
      (1 - ε / (2 + 3 * ε)) ^ 2 * I.highestOther m 0 2 ≤ 1 + 3 * ε ∧
      1 / 2 ≤ I.highestOther m 0 3 ∧ 1 + 3 * ε < (1 - ε / (2 + 3 * ε)) ^ 3 * m 0 := by
  set β := ε / (2 + 3 * ε) with hβdef
  have h23 : 0 < 2 + 3 * ε := by linarith
  have hβ0 : 0 ≤ β := div_nonneg hε.le h23.le
  have hβ1 : β < 1 / 2 := by
    rw [hβdef, div_lt_iff₀ h23]; linarith
  have hkey : (1 - β) * (2 + 3 * ε) = 2 + 2 * ε := by
    rw [hβdef]; field_simp; ring
  have h1β : 0 < 1 - β := by linarith
  have hq4 : (1 - β) ^ 4 ≤ (1 - β) ^ 3 := pow_le_pow_of_le_one h1β.le (by linarith) (by norm_num)
  have hq3 : (1 - β) ^ 3 ≤ 1 := pow_le_one₀ h1β.le (by linarith)
  have hMpos : 0 < M := by
    by_contra hc; push Not at hc
    have : (1 - β) ^ 4 * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  have hM3 : 1 + 3 * ε < (1 - β) ^ 3 * M := by
    have := mul_le_mul_of_nonneg_right hq4 hMpos.le; linarith
  have hM1 : 1 + 3 * ε < M := by
    have := mul_le_mul_of_nonneg_right hq3 hMpos.le; linarith
  refine ⟨nasI ε M, nasm M, nasx, rfl, rfl, rfl, rfl, rfl, nas_eq ε M β hε hM1 hβ0 hβ1 hkey,
    nas_p00 ε M hMpos, nas_p01 ε M hMpos, (nas_p02 ε M hε).ge, ?_, nas_p03 ε M, ?_⟩
  · rw [nas_p02 ε M hε]
    have : (1 - β) ^ 2 ≤ 1 := pow_le_one₀ h1β.le (by linarith)
    nlinarith
  · simpa [nasm] using hM3
