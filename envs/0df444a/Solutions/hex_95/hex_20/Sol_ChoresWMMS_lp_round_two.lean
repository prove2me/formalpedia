-- Prove2me | solution 1 for ChoresWMMS.lp_round_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:51:33.7083+00:00
-- url     : https://prove2.me/submissions/5292ea09-7231-4323-ae3f-e55ebd5ccd5f

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
import Theorems.hex_c7.hex_ea.Thm_ShmoysTardos_lp_rounding

open ChoresWMMS in
theorem solution {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hI : I.Valid)
    (T : Fin n → ℝ) (x : Fin n → Fin m → ℝ) (hx0 : ∀ i j, 0 ≤ x i j)
    (hx1 : ∀ j, ∑ i, x i j = 1) (helig : ∀ i j, 0 < x i j → I.v i j ≤ T i)
    (hload : ∀ i, ∑ j, I.v i j * x i j ≤ T i) :
    ∃ A : Fin m → Fin n, ∀ i, I.cost i (bundle A i) ≤ 2 * T i := by
  have hv := hI.2
  have hT : ∀ i, 0 ≤ T i := fun i =>
    le_trans (Finset.sum_nonneg (fun j _ => mul_nonneg (hv i j) (hx0 i j))) (hload i)
  obtain ⟨σ, hσ, -, hσload⟩ := ShmoysTardos.lp_rounding (fun i j => I.v i j / T i)
    (fun _ _ => (0 : ℝ)) 1 1 (fun i j => div_nonneg (hv i j) (hT i)) x hx0 hx1
    (by
      intro i
      rcases (hT i).lt_or_eq with hpos | hzero
      · have : ∑ j, I.v i j / T i * x i j = (∑ j, I.v i j * x i j) / T i := by
          rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
        rw [this, div_le_one hpos]; exact hload i
      · simp [← hzero])
    zero_le_one
    (by
      intro i j hpos
      rcases (hT i).lt_or_eq with hTp | hzero
      · rw [div_le_one hTp]; exact helig i j hpos
      · simp [← hzero])
  refine ⟨σ, fun i => ?_⟩
  unfold Instance.cost bundle
  rcases (hT i).lt_or_eq with hTp | hzero
  · have h := hσload i
    have : ∑ j ∈ Finset.univ.filter (fun j => σ j = i), I.v i j =
        T i * ∑ j ∈ Finset.univ.filter (fun j => σ j = i), I.v i j / T i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; field_simp
    rw [this]
    nlinarith
  · have : ∀ j ∈ Finset.univ.filter (fun j => σ j = i), I.v i j ≤ 0 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have := helig i j (by rw [← hj]; exact hσ j)
      rw [← hzero] at this; exact this
    have := Finset.sum_nonpos this
    rw [← hzero]; linarith
