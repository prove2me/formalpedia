-- Prove2me | solution 1 for primeGaps168_ordered_nine_volume
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:50:13.415391+00:00
-- url     : https://prove2.me/submissions/b8724ca8-a664-408d-8a9f-312500844b9d

import Mathlib
open MeasureTheory Finset
set_option maxHeartbeats 6000000 in
theorem solution (a : ℝ) (hr : 0 ≤ 9*a-4) (D : Set (Fin 8 → ℝ))
    (h : ∀ x ∈ D, x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4 ∧ x 4 ≤ x 5 ∧ x 5 ≤ x 6 ∧ x 6 ≤ x 7 ∧ x 7 ≤ 1 - ∑ i, x i ∧ x 5 + x 6 + x 7 + (1 - ∑ i, x i) ≤ a) :
    volume D ≤ ENNReal.ofReal ((9*a-4)^8 / (829440000*40320)) := by
  let S (n : ℕ) (r : ℝ) := {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}
  have vol (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
      volume (S n r) = ENNReal.ofReal (r^n / (n.factorial : ℝ)) := by
    induction n generalizing r with
    | zero =>
      have he : S 0 r = Set.pi Set.univ (fun _ => Set.univ) := by
        ext x
        simp [S,hr]
      rw [he, show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
        Measure.pi_pi]
      simp
    | succ n ih =>
      let T := {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧
        p.1 + ∑ i, p.2 i ≤ r}
      have hm : MeasurableSet T := by
        unfold T
        simp only [Set.ofPred_and, Set.ofPred_forall]
        exact (measurableSet_le measurable_const measurable_fst).inter
          ((MeasurableSet.iInter fun i => measurableSet_le measurable_const
            ((measurable_pi_apply i).comp measurable_snd)).inter
              (measurableSet_le (show Measurable (fun p : ℝ × (Fin n → ℝ) => p.1 + ∑ i, p.2 i) by fun_prop) measurable_const))
      have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
      have he : S (n+1) r =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ⁻¹' T := by
        ext x
        change ((∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r) ↔
          (0 ≤ x 0 ∧ (∀ i : Fin n, 0 ≤ x ((0 : Fin (n+1)).succAbove i)) ∧
          x 0 + ∑ i : Fin n, x ((0 : Fin (n+1)).succAbove i) ≤ r)
        simp only [Fin.zero_succAbove, Fin.sum_univ_succ, Fin.forall_fin_succ, and_assoc]
      rw [he,hp.measure_preimage hm.nullMeasurableSet,
        show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
        Measure.prod_apply hm]
      have slice (t : ℝ) : volume (Prod.mk t ⁻¹' T) =
          (Set.Icc 0 r).indicator (fun u => ENNReal.ofReal ((r-u)^n / (n.factorial : ℝ))) t := by
        by_cases ht : t ∈ Set.Icc 0 r
        · have hs' : Prod.mk t ⁻¹' T = S n (r-t) := by
            ext y
            simp only [T,S,Set.mem_preimage,Set.mem_ofPred_eq,ht.1,true_and,le_sub_iff_add_le',
              add_comm t]
          rw [hs', ih _ (sub_nonneg.mpr ht.2), Set.indicator_of_mem ht]
        · have hz : Prod.mk t ⁻¹' T = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro y hy
            exact ht ⟨hy.1, (le_add_of_nonneg_right (sum_nonneg fun i _ => hy.2.1 i)).trans hy.2.2⟩
          rw [hz,measure_empty,Set.indicator_of_notMem ht]
      simp_rw [slice]
      rw [lintegral_indicator measurableSet_Icc]
      have hi : IntegrableOn (fun t : ℝ => (r-t)^n / (n.factorial : ℝ)) (Set.Icc 0 r) :=
        (show Continuous (fun t : ℝ => (r-t)^n / (n.factorial : ℝ)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
      have hn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 r)] fun t => (r-t)^n / (n.factorial : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_div, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_comp_sub_left (fun t => t^n) r,
        integral_pow,sub_zero,sub_self,zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ]
      congr 1
      push_cast
      rw [div_div]

  let M := (!![-4,4,0,0,0,0,0,0;0,-8,8,0,0,0,0,0;0,0,-12,12,0,0,0,0;0,0,0,-16,16,0,0,0;0,0,0,0,-20,20,0,0;0,0,0,0,0,-15,15,0;0,0,0,0,0,0,-10,10;-5,-5,-5,-5,-5,-5,-5,-10] : Matrix (Fin 8) (Fin 8) ℝ)
  have det : |M.det| = 829440000 := by
    have c3 (x y z : ℝ) (v : Fin 0 → ℝ) : Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons z v)) (2 : Fin 3) = z := rfl
    have c4 (x y z : ℝ) (v : Fin 1 → ℝ) : Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons z v)) (2 : Fin 4) = z := rfl
    have c5 (x y z : ℝ) (v : Fin 2 → ℝ) : Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons z v)) (2 : Fin 5) = z := rfl
    have c6 (x y z : ℝ) (v : Fin 3 → ℝ) : Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons z v)) (2 : Fin 6) = z := rfl
    have c7 (x y z : ℝ) (v : Fin 4 → ℝ) : Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons z v)) (2 : Fin 7) = z := rfl
    have c8 (x y z : ℝ) (v : Fin 5 → ℝ) : Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons z v)) (2 : Fin 8) = z := rfl
    have minor0 : (!![-10,10;-5,-10] : Matrix (Fin 2) (Fin 2) ℝ).det = 150 := by
      norm_num [Matrix.det_fin_two]
    have minor1 : (!![0,10;-5,-10] : Matrix (Fin 2) (Fin 2) ℝ).det = 50 := by
      norm_num [Matrix.det_fin_two]
    have minor2 : (!![-15,15,0;0,-10,10;-5,-5,-10] : Matrix (Fin 3) (Fin 3) ℝ).det = -3000 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
      have eq0 : (!![-15,15,0;0,-10,10;-5,-5,-10] : Matrix (Fin 3) (Fin 3) ℝ).submatrix Fin.succ (Fin.succAbove (0:Fin 3)) = (!![-10,10;-5,-10] : Matrix (Fin 2) (Fin 2) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq0]
      have eq1 : (!![-15,15,0;0,-10,10;-5,-5,-10] : Matrix (Fin 3) (Fin 3) ℝ).submatrix Fin.succ (Fin.succAbove (Fin.succ 0 : Fin 3)) = (!![0,10;-5,-10] : Matrix (Fin 2) (Fin 2) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq1]
      rw [minor0, minor1]
      norm_num [c3,c4,c5,c6,c7,c8]
    have minor3 : (!![0,15,0;0,-10,10;-5,-5,-10] : Matrix (Fin 3) (Fin 3) ℝ).det = -750 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
      have eq1 : (!![0,15,0;0,-10,10;-5,-5,-10] : Matrix (Fin 3) (Fin 3) ℝ).submatrix Fin.succ (Fin.succAbove (Fin.succ 0 : Fin 3)) = (!![0,10;-5,-10] : Matrix (Fin 2) (Fin 2) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq1]
      rw [minor1]
      norm_num [c3,c4,c5,c6,c7,c8]
    have minor4 : (!![-20,20,0,0;0,-15,15,0;0,0,-10,10;-5,-5,-5,-10] : Matrix (Fin 4) (Fin 4) ℝ).det = 75000 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
      have eq0 : (!![-20,20,0,0;0,-15,15,0;0,0,-10,10;-5,-5,-5,-10] : Matrix (Fin 4) (Fin 4) ℝ).submatrix Fin.succ (Fin.succAbove (0:Fin 4)) = (!![-15,15,0;0,-10,10;-5,-5,-10] : Matrix (Fin 3) (Fin 3) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq0]
      have eq1 : (!![-20,20,0,0;0,-15,15,0;0,0,-10,10;-5,-5,-5,-10] : Matrix (Fin 4) (Fin 4) ℝ).submatrix Fin.succ (Fin.succAbove (Fin.succ 0 : Fin 4)) = (!![0,15,0;0,-10,10;-5,-5,-10] : Matrix (Fin 3) (Fin 3) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq1]
      rw [minor2, minor3]
      norm_num [c3,c4,c5,c6,c7,c8]
    have minor5 : (!![0,20,0,0;0,-15,15,0;0,0,-10,10;-5,-5,-5,-10] : Matrix (Fin 4) (Fin 4) ℝ).det = 15000 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
      have eq1 : (!![0,20,0,0;0,-15,15,0;0,0,-10,10;-5,-5,-5,-10] : Matrix (Fin 4) (Fin 4) ℝ).submatrix Fin.succ (Fin.succAbove (Fin.succ 0 : Fin 4)) = (!![0,15,0;0,-10,10;-5,-5,-10] : Matrix (Fin 3) (Fin 3) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq1]
      rw [minor3]
      norm_num [c3,c4,c5,c6,c7,c8]
    have minor6 : (!![-16,16,0,0,0;0,-20,20,0,0;0,0,-15,15,0;0,0,0,-10,10;-5,-5,-5,-5,-10] : Matrix (Fin 5) (Fin 5) ℝ).det = -1440000 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
      have eq0 : (!![-16,16,0,0,0;0,-20,20,0,0;0,0,-15,15,0;0,0,0,-10,10;-5,-5,-5,-5,-10] : Matrix (Fin 5) (Fin 5) ℝ).submatrix Fin.succ (Fin.succAbove (0:Fin 5)) = (!![-20,20,0,0;0,-15,15,0;0,0,-10,10;-5,-5,-5,-10] : Matrix (Fin 4) (Fin 4) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq0]
      have eq1 : (!![-16,16,0,0,0;0,-20,20,0,0;0,0,-15,15,0;0,0,0,-10,10;-5,-5,-5,-5,-10] : Matrix (Fin 5) (Fin 5) ℝ).submatrix Fin.succ (Fin.succAbove (Fin.succ 0 : Fin 5)) = (!![0,20,0,0;0,-15,15,0;0,0,-10,10;-5,-5,-5,-10] : Matrix (Fin 4) (Fin 4) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq1]
      rw [minor4, minor5]
      norm_num [c3,c4,c5,c6,c7,c8]
    have minor7 : (!![0,16,0,0,0;0,-20,20,0,0;0,0,-15,15,0;0,0,0,-10,10;-5,-5,-5,-5,-10] : Matrix (Fin 5) (Fin 5) ℝ).det = -240000 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
      have eq1 : (!![0,16,0,0,0;0,-20,20,0,0;0,0,-15,15,0;0,0,0,-10,10;-5,-5,-5,-5,-10] : Matrix (Fin 5) (Fin 5) ℝ).submatrix Fin.succ (Fin.succAbove (Fin.succ 0 : Fin 5)) = (!![0,20,0,0;0,-15,15,0;0,0,-10,10;-5,-5,-5,-10] : Matrix (Fin 4) (Fin 4) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq1]
      rw [minor5]
      norm_num [c3,c4,c5,c6,c7,c8]
    have minor8 : (!![-12,12,0,0,0,0;0,-16,16,0,0,0;0,0,-20,20,0,0;0,0,0,-15,15,0;0,0,0,0,-10,10;-5,-5,-5,-5,-5,-10] : Matrix (Fin 6) (Fin 6) ℝ).det = 20160000 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
      have eq0 : (!![-12,12,0,0,0,0;0,-16,16,0,0,0;0,0,-20,20,0,0;0,0,0,-15,15,0;0,0,0,0,-10,10;-5,-5,-5,-5,-5,-10] : Matrix (Fin 6) (Fin 6) ℝ).submatrix Fin.succ (Fin.succAbove (0:Fin 6)) = (!![-16,16,0,0,0;0,-20,20,0,0;0,0,-15,15,0;0,0,0,-10,10;-5,-5,-5,-5,-10] : Matrix (Fin 5) (Fin 5) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq0]
      have eq1 : (!![-12,12,0,0,0,0;0,-16,16,0,0,0;0,0,-20,20,0,0;0,0,0,-15,15,0;0,0,0,0,-10,10;-5,-5,-5,-5,-5,-10] : Matrix (Fin 6) (Fin 6) ℝ).submatrix Fin.succ (Fin.succAbove (Fin.succ 0 : Fin 6)) = (!![0,16,0,0,0;0,-20,20,0,0;0,0,-15,15,0;0,0,0,-10,10;-5,-5,-5,-5,-10] : Matrix (Fin 5) (Fin 5) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq1]
      rw [minor6, minor7]
      norm_num [c3,c4,c5,c6,c7,c8]
    have minor9 : (!![0,12,0,0,0,0;0,-16,16,0,0,0;0,0,-20,20,0,0;0,0,0,-15,15,0;0,0,0,0,-10,10;-5,-5,-5,-5,-5,-10] : Matrix (Fin 6) (Fin 6) ℝ).det = 2880000 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
      have eq1 : (!![0,12,0,0,0,0;0,-16,16,0,0,0;0,0,-20,20,0,0;0,0,0,-15,15,0;0,0,0,0,-10,10;-5,-5,-5,-5,-5,-10] : Matrix (Fin 6) (Fin 6) ℝ).submatrix Fin.succ (Fin.succAbove (Fin.succ 0 : Fin 6)) = (!![0,16,0,0,0;0,-20,20,0,0;0,0,-15,15,0;0,0,0,-10,10;-5,-5,-5,-5,-10] : Matrix (Fin 5) (Fin 5) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq1]
      rw [minor7]
      norm_num [c3,c4,c5,c6,c7,c8]
    have minor10 : (!![-8,8,0,0,0,0,0;0,-12,12,0,0,0,0;0,0,-16,16,0,0,0;0,0,0,-20,20,0,0;0,0,0,0,-15,15,0;0,0,0,0,0,-10,10;-5,-5,-5,-5,-5,-5,-10] : Matrix (Fin 7) (Fin 7) ℝ).det = -184320000 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
      have eq0 : (!![-8,8,0,0,0,0,0;0,-12,12,0,0,0,0;0,0,-16,16,0,0,0;0,0,0,-20,20,0,0;0,0,0,0,-15,15,0;0,0,0,0,0,-10,10;-5,-5,-5,-5,-5,-5,-10] : Matrix (Fin 7) (Fin 7) ℝ).submatrix Fin.succ (Fin.succAbove (0:Fin 7)) = (!![-12,12,0,0,0,0;0,-16,16,0,0,0;0,0,-20,20,0,0;0,0,0,-15,15,0;0,0,0,0,-10,10;-5,-5,-5,-5,-5,-10] : Matrix (Fin 6) (Fin 6) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq0]
      have eq1 : (!![-8,8,0,0,0,0,0;0,-12,12,0,0,0,0;0,0,-16,16,0,0,0;0,0,0,-20,20,0,0;0,0,0,0,-15,15,0;0,0,0,0,0,-10,10;-5,-5,-5,-5,-5,-5,-10] : Matrix (Fin 7) (Fin 7) ℝ).submatrix Fin.succ (Fin.succAbove (Fin.succ 0 : Fin 7)) = (!![0,12,0,0,0,0;0,-16,16,0,0,0;0,0,-20,20,0,0;0,0,0,-15,15,0;0,0,0,0,-10,10;-5,-5,-5,-5,-5,-10] : Matrix (Fin 6) (Fin 6) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq1]
      rw [minor8, minor9]
      norm_num [c3,c4,c5,c6,c7,c8]
    have minor11 : (!![0,8,0,0,0,0,0;0,-12,12,0,0,0,0;0,0,-16,16,0,0,0;0,0,0,-20,20,0,0;0,0,0,0,-15,15,0;0,0,0,0,0,-10,10;-5,-5,-5,-5,-5,-5,-10] : Matrix (Fin 7) (Fin 7) ℝ).det = -23040000 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
      have eq1 : (!![0,8,0,0,0,0,0;0,-12,12,0,0,0,0;0,0,-16,16,0,0,0;0,0,0,-20,20,0,0;0,0,0,0,-15,15,0;0,0,0,0,0,-10,10;-5,-5,-5,-5,-5,-5,-10] : Matrix (Fin 7) (Fin 7) ℝ).submatrix Fin.succ (Fin.succAbove (Fin.succ 0 : Fin 7)) = (!![0,12,0,0,0,0;0,-16,16,0,0,0;0,0,-20,20,0,0;0,0,0,-15,15,0;0,0,0,0,-10,10;-5,-5,-5,-5,-5,-10] : Matrix (Fin 6) (Fin 6) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq1]
      rw [minor9]
      norm_num [c3,c4,c5,c6,c7,c8]
    have minor12 : (!![-4,4,0,0,0,0,0,0;0,-8,8,0,0,0,0,0;0,0,-12,12,0,0,0,0;0,0,0,-16,16,0,0,0;0,0,0,0,-20,20,0,0;0,0,0,0,0,-15,15,0;0,0,0,0,0,0,-10,10;-5,-5,-5,-5,-5,-5,-5,-10] : Matrix (Fin 8) (Fin 8) ℝ).det = 829440000 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
      have eq0 : (!![-4,4,0,0,0,0,0,0;0,-8,8,0,0,0,0,0;0,0,-12,12,0,0,0,0;0,0,0,-16,16,0,0,0;0,0,0,0,-20,20,0,0;0,0,0,0,0,-15,15,0;0,0,0,0,0,0,-10,10;-5,-5,-5,-5,-5,-5,-5,-10] : Matrix (Fin 8) (Fin 8) ℝ).submatrix Fin.succ (Fin.succAbove (0:Fin 8)) = (!![-8,8,0,0,0,0,0;0,-12,12,0,0,0,0;0,0,-16,16,0,0,0;0,0,0,-20,20,0,0;0,0,0,0,-15,15,0;0,0,0,0,0,-10,10;-5,-5,-5,-5,-5,-5,-10] : Matrix (Fin 7) (Fin 7) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq0]
      have eq1 : (!![-4,4,0,0,0,0,0,0;0,-8,8,0,0,0,0,0;0,0,-12,12,0,0,0,0;0,0,0,-16,16,0,0,0;0,0,0,0,-20,20,0,0;0,0,0,0,0,-15,15,0;0,0,0,0,0,0,-10,10;-5,-5,-5,-5,-5,-5,-5,-10] : Matrix (Fin 8) (Fin 8) ℝ).submatrix Fin.succ (Fin.succAbove (Fin.succ 0 : Fin 8)) = (!![0,8,0,0,0,0,0;0,-12,12,0,0,0,0;0,0,-16,16,0,0,0;0,0,0,-20,20,0,0;0,0,0,0,-15,15,0;0,0,0,0,0,-10,10;-5,-5,-5,-5,-5,-5,-10] : Matrix (Fin 7) (Fin 7) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [eq1]
      rw [minor10, minor11]
      norm_num [c3,c4,c5,c6,c7,c8]
    rw [show M.det = 829440000 from minor12]
    norm_num
  let b : Fin 8 → ℝ := ![0,0,0,0,0,0,0,5]
  have sub : (Matrix.toLin' M) '' D ⊆ (fun y => b + y) ⁻¹' S 8 (9*a-4) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,ht⟩ := h x hx
    norm_num [Fin.sum_univ_succ] at h7 ht
    change (∀ i, 0 ≤ (b + M.mulVec x) i) ∧ ∑ i, (b + M.mulVec x) i ≤ 9*a-4
    constructor
    · intro i
      fin_cases i <;> norm_num [b,M,Matrix.vecHead,Matrix.vecTail, Matrix.mulVec_apply_eq_sum,Fin.sum_univ_succ] <;> linarith!
    · norm_num [b,M,Matrix.vecHead,Matrix.vecTail, Matrix.mulVec_apply_eq_sum,Fin.sum_univ_succ]
      linarith!
  have hv := measure_mono (μ := volume) sub
  rw [volume.addHaar_image_linearMap,LinearMap.det_toLin',det,measure_preimage_add,vol _ _ hr] at hv
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : ENNReal.ofReal 829440000 ≠ 0)
    ENNReal.ofReal_ne_top).mp
  refine hv.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  norm_num [Nat.factorial]
  ring
