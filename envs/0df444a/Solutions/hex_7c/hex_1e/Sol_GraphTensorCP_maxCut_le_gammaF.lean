-- Prove2me | solution 1 for GraphTensorCP_maxCut_le_gammaF
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T20:32:55.245576+00:00
-- url     : https://prove2.me/submissions/3b26b932-1224-418f-8917-63b6205fc7f0

import Mathlib
import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_06.hex_92.Def_GraphTensorCP_maxCut
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Theorems.hex_7b.hex_c4.Thm_GraphTensorCP_proposition_A_4
import Theorems.hex_f2.hex_13.Thm_GraphTensorCP_lemma_2_28

universe u
open GraphTensorCP

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsWeightMatrix W) :
    maxCut W ≤ gammaF K hn W := by
  have : Nonempty {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ} := by
    refine ⟨⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, fun heq => ?_⟩⟩
    have h1 : (⟨1, hn⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) := heq ▸ Finset.mem_univ _
    simp at h1
  refine ciSup_le fun S => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set C : ℝ := ((n * n : ℕ) : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨s, hs_gt⟩ := exists_nat_gt (2 * C / ε)
  have hsR_pos : (0 : ℝ) < (s : ℝ) := lt_trans (div_pos (by positivity) hε) hs_gt
  let Q_s : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun i j => if i = j then 1 else 2 ^ Nat.floor ((s : ℝ) * W i j)
  have hQ_s : IsDimMatrix Q_s := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, Q_s, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg (Ne.symm hij), if_neg hij, hW.1.apply i j]
    · intro i j
      dsimp [Q_s]
      split_ifs
      · exact le_rfl
      · exact Nat.one_le_pow _ 2 zero_lt_two
    · intro i
      simp [Q_s]
  have hlogQ_wt : IsWeightMatrix (logWeight Q_s) := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      simp [logWeight, hQ_s.1.apply i j]
    · intro i
      simp [logWeight, hQ_s.2.2 i]
    · intro i j
      simp only [logWeight]
      exact Real.logb_nonneg one_lt_two (by exact_mod_cast hQ_s.2.1 i j)
  let W_s : Matrix (Fin n) (Fin n) ℝ := (s : ℝ)⁻¹ • logWeight Q_s
  have hWs_wt : IsWeightMatrix W_s := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      simp [W_s, hlogQ_wt.1.apply i j]
    · intro i
      simp [W_s, hlogQ_wt.2.1 i]
    · intro i j
      simp only [W_s, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hsR_pos.le) (hlogQ_wt.2.2 i j)
  have hdiff_ij : ∀ i j : Fin n, i < j →
      0 ≤ W i j - W_s i j ∧ W i j - W_s i j ≤ (s : ℝ)⁻¹ := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hlog_eq : logWeight Q_s i j = (Nat.floor ((s : ℝ) * W i j) : ℝ) := by
      simp only [logWeight, Q_s, Matrix.of_apply, if_neg hne, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]
    simp only [W_s, Matrix.smul_apply, smul_eq_mul, hlog_eq]
    have hfl_le : (Nat.floor ((s : ℝ) * W i j) : ℝ) ≤ (s : ℝ) * W i j :=
      Nat.floor_le (mul_nonneg hsR_pos.le (hW.2.2 i j))
    have hfl_lt : (s : ℝ) * W i j < (Nat.floor ((s : ℝ) * W i j) : ℝ) + 1 :=
      Nat.lt_floor_add_one ((s : ℝ) * W i j)
    constructor
    · have h1 : (s : ℝ)⁻¹ * (Nat.floor ((s : ℝ) * W i j) : ℝ) ≤ (s : ℝ)⁻¹ * ((s : ℝ) * W i j) :=
        mul_le_mul_of_nonneg_left hfl_le (inv_nonneg.mpr hsR_pos.le)
      rw [inv_mul_cancel_left₀ hsR_pos.ne'] at h1
      linarith
    · have h2 : (s : ℝ)⁻¹ * ((s : ℝ) * W i j) <
          (s : ℝ)⁻¹ * ((Nat.floor ((s : ℝ) * W i j) : ℝ) + 1) :=
        mul_lt_mul_of_pos_left hfl_lt (inv_pos.mpr hsR_pos)
      rw [inv_mul_cancel_left₀ hsR_pos.ne', mul_add, mul_one] at h2
      linarith
  have hQs_cut : cutWeight (logWeight Q_s) S.1 ≤ gammaF K hn (logWeight Q_s) := by
    have h1 : cutWeight (logWeight Q_s) S.1 ≤ maxCut (logWeight Q_s) := by
      dsimp only [maxCut]
      exact le_ciSup (Finite.bddAbove_range
        (fun T : {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ} =>
          cutWeight (logWeight Q_s) T.1)) S
    have h2 : maxCut (logWeight Q_s) ≤ Real.logb 2 (MME.tensorAsymptoticRank (wt K Q_s)) :=
      ((proposition_A_4 hn).1 Q_s hQ_s).1
    have h3 : gammaF K hn (logWeight Q_s) = Real.logb 2 (MME.tensorAsymptoticRank (wt K Q_s)) :=
      (lemma_2_28 hn).1 Q_s hQ_s
    linarith
  have hWs_cut : cutWeight W_s S.1 ≤ gammaF K hn W_s := by
    have hscale_cut : cutWeight W_s S.1 = (s : ℝ)⁻¹ * cutWeight (logWeight Q_s) S.1 := by
      simp only [cutWeight, W_s, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have hscale_gamma : gammaF K hn W_s = (s : ℝ)⁻¹ * gammaF K hn (logWeight Q_s) :=
      (lemma_2_28 hn).2.2.2.2.1 (logWeight Q_s) hlogQ_wt (s : ℝ)⁻¹ (inv_nonneg.mpr hsR_pos.le)
    rw [hscale_cut, hscale_gamma]
    exact mul_le_mul_of_nonneg_left hQs_cut (inv_nonneg.mpr hsR_pos.le)
  have hsum_inv : (∑ _i : Fin n, ∑ _j : Fin n, (s : ℝ)⁻¹) = ((n * n : ℕ) : ℝ) * (s : ℝ)⁻¹ := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hcut_diff : cutWeight W S.1 - cutWeight W_s S.1 ≤ ((n * n : ℕ) : ℝ) * (s : ℝ)⁻¹ := by
    simp only [cutWeight, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j ∧ (i ∈ S.1 ↔ j ∉ S.1) then W i j else 0) -
            (if i < j ∧ (i ∈ S.1 ↔ j ∉ S.1) then W_s i j else 0))
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (s : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact (hdiff_ij i j h.1).2
          · rw [sub_zero]; exact inv_nonneg.mpr hsR_pos.le
      _ = ((n * n : ℕ) : ℝ) * (s : ℝ)⁻¹ := hsum_inv
  have hexp_diff : gammaF K hn W_s - gammaF K hn W ≤ ((n * n : ℕ) : ℝ) * (s : ℝ)⁻¹ := by
    have hlip := (lemma_2_28 (K := K) hn).2.2.2.2.2.2 W_s W hWs_wt hW
    have habs_le : (∑ i : Fin n, ∑ j : Fin n, if i < j then |W_s i j - W i j| else 0) ≤
        ((n * n : ℕ) : ℝ) * (s : ℝ)⁻¹ := by
      calc (∑ i : Fin n, ∑ j : Fin n, if i < j then |W_s i j - W i j| else 0)
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (s : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs with h
            · rw [abs_sub_comm, abs_of_nonneg (hdiff_ij i j h).1]
              exact (hdiff_ij i j h).2
            · exact inv_nonneg.mpr hsR_pos.le
        _ = ((n * n : ℕ) : ℝ) * (s : ℝ)⁻¹ := hsum_inv
    linarith [(abs_le.mp hlip).2]
  have hsmall : 2 * (((n * n : ℕ) : ℝ) * (s : ℝ)⁻¹) ≤ ε := by
    have h1 : 2 * ((n * n : ℕ) : ℝ) < (s : ℝ) * ε := by
      have hmul := (div_lt_iff₀ hε).mp hs_gt
      have hltC : ((n * n : ℕ) : ℝ) < C := by dsimp [C]; linarith
      linarith
    calc 2 * (((n * n : ℕ) : ℝ) * (s : ℝ)⁻¹)
        = (2 * ((n * n : ℕ) : ℝ)) * (s : ℝ)⁻¹ := by ring
      _ ≤ ((s : ℝ) * ε) * (s : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1.le (inv_nonneg.mpr hsR_pos.le)
      _ = ε := by rw [mul_comm (s : ℝ) ε, mul_assoc, mul_inv_cancel₀ hsR_pos.ne', mul_one]
  linarith
