-- Prove2me | solution 1 for AutobidInapprox.dominated_never_wins_approx_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:06:24.697573+00:00
-- url     : https://prove2.me/submissions/0c0c6865-a371-48a0-a328-86eb1c68093d

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem dws_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c := by
  classical
  exact (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

noncomputable def dwsV (β M : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1, M], ![M / (1 - β), 0]]

noncomputable def dwsI (β M : ℝ) : Instance (Fin 2) (Fin 2) :=
  ⟨dwsV β M, M, fun _ => 0, fun _ _ => 0⟩

noncomputable def dwsm (M : ℝ) : Fin 2 → ℝ := ![M, 1]

noncomputable def dwsx : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]

theorem dws_bid (β M : ℝ) (i j : Fin 2) :
    (dwsI β M).bid (dwsm M) i j = dwsm M i * dwsV β M i j := rfl

theorem dws_h00 (β M : ℝ) (hβ1 : β < 1) (hM : 1 ≤ M) :
    (dwsI β M).highestOther (dwsm M) 0 0 ≤ M / (1 - β) := by
  have hpos : 0 < 1 - β := by linarith
  apply dws_ho_le _ _ 0 0 (by positivity)
  intro i' hi'
  fin_cases i'
  · exact absurd rfl hi'
  · simp only [dws_bid]; simp [dwsm, dwsV]

theorem dws_h01 (β M : ℝ) : (dwsI β M).highestOther (dwsm M) 0 1 ≤ 0 := by
  apply dws_ho_le _ _ 0 1 le_rfl
  intro i' hi'
  fin_cases i'
  · exact absurd rfl hi'
  · simp only [dws_bid]; simp [dwsm, dwsV]

theorem dws_eq (β M : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hM : 1 ≤ M) :
    (dwsI β M).IsApproxEquilibrium β (dwsm M) dwsx := by
  have hpos : 0 < 1 - β := by linarith
  have hne : (1 - β) ≠ 0 := hpos.ne'
  have hk : (1 - β) * (M / (1 - β)) = M := by field_simp
  have h00 := dws_h00 β M hβ1 hM
  have h01 := dws_h01 β M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [dwsm, dwsI] <;> linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [dwsx]
  · intro i j hx i'
    fin_cases i <;> fin_cases j <;> simp [dwsx] at hx <;> fin_cases i' <;>
      (simp only [dws_bid]; simp [dwsm, dwsV]) <;>
      first | linarith | nlinarith [hk, hβ0, hβ1, hM]
  · intro j
    fin_cases j <;> simp [dwsx, Fin.sum_univ_two]
  · intro i
    fin_cases i
    · have r : ∑ j, dwsx 0 j * (dwsI β M).highestOther (dwsm M) 0 j =
          (dwsI β M).highestOther (dwsm M) 0 0 + (dwsI β M).highestOther (dwsm M) 0 1 := by
        simp [dwsx, Fin.sum_univ_two]
      have rv : ∑ j, dwsx 0 j * (dwsI β M).val 0 j = 1 + M := by
        simp [dwsx, Fin.sum_univ_two, dwsI, dwsV]
      show (1 - β) * ∑ j, dwsx 0 j * (dwsI β M).highestOther (dwsm M) 0 j ≤
        ∑ j, dwsx 0 j * (dwsI β M).val 0 j
      rw [r, rv]
      calc (1 - β) * ((dwsI β M).highestOther (dwsm M) 0 0 +
            (dwsI β M).highestOther (dwsm M) 0 1)
          ≤ (1 - β) * (M / (1 - β)) := mul_le_mul_of_nonneg_left (by linarith) hpos.le
        _ = M := hk
        _ ≤ 1 + M := by linarith
    · simp [dwsx, Fin.sum_univ_two]
  · intro i hi
    fin_cases i
    · exact absurd (by simp [dwsm, dwsI]) hi
    · simp [dwsx, Fin.sum_univ_two]

theorem solution (β M : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hM : 1 ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ 0 < I.val 0 0 ∧ I.M * I.val 0 0 = (1 - β) * I.val 1 0 ∧
      I.IsApproxEquilibrium β m x ∧ x 0 0 = 1 := by
  have hne : (1 - β) ≠ 0 := by linarith
  refine ⟨dwsI β M, dwsm M, dwsx, rfl, by simp [dwsI, dwsV], ?_, dws_eq β M hβ0 hβ1 hM,
    by simp [dwsx]⟩
  simp [dwsI, dwsV]
  field_simp
