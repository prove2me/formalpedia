-- Prove2me | solution 1 for GraphTensorCP.Supplement.theorem_5_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T21:42:14.775402+00:00
-- url     : https://prove2.me/submissions/401c1e4b-f599-4d6c-80a4-fc267120129c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_06.hex_92.Def_GraphTensorCP_maxCut
import Definitions.hex_52.hex_19.Def_GraphTensorCP_uCPDelta
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Definitions.hex_d8.hex_d7.Def_GraphTensorCP_Supplement_uCP
import Definitions.hex_30.hex_20.Def_mme_tensor_rank
import Definitions.hex_13.hex_e3.Def_mme_duality
import Theorems.hex_7c.hex_1e.Thm_GraphTensorCP_maxCut_le_gammaF
import Theorems.hex_2e.hex_b0.Thm_GraphTensorCP_lemma_5_1
import Theorems.hex_26.hex_10.Thm_GraphTensorCP_lemma_5_4
import Theorems.hex_7b.hex_c4.Thm_GraphTensorCP_proposition_A_4
import Theorems.hex_f2.hex_13.Thm_GraphTensorCP_lemma_2_28
import Theorems.hex_2d.hex_60.Thm_GraphTensorCP_lemma_2_25

universe u

open GraphTensorCP GraphTensorCP.Supplement

private lemma q_one_sub_two {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hsymm : P.IsSymm) (hdiag : ∀ i, P i i = 0) (x : Fin n → ℝ) :
    MurtyKabadi.Reduction.Q (Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P) x =
    (∑ i, x i) ^ 2 - 4 * ∑ i, ∑ j, if i < j then x i * x j * P i j else 0 := by
  have hQ : MurtyKabadi.Reduction.Q (Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • P) x =
      (∑ i, ∑ j, x i * x j) - 2 * ∑ i, ∑ j, x i * x j * P i j := by
    simp only [MurtyKabadi.Reduction.Q, dotProduct, Matrix.mulVec, Matrix.sub_apply,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ i, x i * ∑ j, (1 - 2 * P i j) * x j =
        (∑ j, x i * x j) - 2 * ∑ j, x i * x j * P i j := fun i => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsq : ∑ i : Fin n, ∑ j : Fin n, x i * x j = (∑ i, x i) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hsplit : ∀ i j : Fin n, x i * x j * P i j =
      (if i < j then x i * x j * P i j else 0) +
      (if j < i then x i * x j * P i j else 0) := fun i j => by
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_pos hij, if_neg hij.not_gt, add_zero]
    · rw [if_neg (lt_irrefl i), hdiag i, mul_zero, add_zero]
    · rw [if_neg hij.not_gt, if_pos hij, zero_add]
  have hswap : ∑ i : Fin n, ∑ j : Fin n, (if j < i then x i * x j * P i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if i < j then x i * x j * P i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [mul_comm (x j) (x i), hsymm.apply i j]
    · rfl
  have hupper : ∑ i : Fin n, ∑ j : Fin n, x i * x j * P i j =
      2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then x i * x j * P i j else 0 := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, x i * x j * P i j =
        (∑ i, ∑ j, if i < j then x i * x j * P i j else 0) +
        (∑ i, ∑ j, if j < i then x i * x j * P i j else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    linarith
  linarith

private lemma sum_outer_prod {n t : ℕ} (β : Fin t → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ nu : Fin t, β nu i * β nu j = ∑ nu : Fin t, (∑ i, β nu i) ^ 2 := by
  calc ∑ i, ∑ j, ∑ nu : Fin t, β nu i * β nu j
      = ∑ i, ∑ nu : Fin t, ∑ j, β nu i * β nu j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ nu : Fin t, ∑ i, ∑ j, β nu i * β nu j := Finset.sum_comm
    _ = ∑ nu : Fin t, (∑ i, β nu i) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]

private lemma specWeight_symm {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (φ : Spec K n hn) (i j : Fin n) : specWeight φ i j = specWeight φ j i := by
  unfold specWeight
  by_cases hij : i = j
  · subst hij; rfl
  · have hdim : edgeDim i j 2 = edgeDim j i 2 := by ext a b; simp [edgeDim, or_comm]
    simp only [if_neg hij, if_neg (Ne.symm hij), edgeTensor, hdim]

private lemma specWeight_isPathCPFeasible {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (φ : Spec K n hn) : IsPathCPFeasible (specWeight φ) := by
  have hsymm : Matrix.IsSymm (specWeight φ) := Matrix.ext fun i j => specWeight_symm φ j i
  have hdiag : ∀ i, specWeight φ i i = 0 := fun i => if_pos rfl
  have hnonneg : ∀ i j, 0 ≤ specWeight φ i j := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact ((lemma_2_25 hn φ).1 i j hij).1
    · simp [specWeight]
    · rw [specWeight_symm]
      exact ((lemma_2_25 hn φ).1 j i hij).1
  refine ⟨hsymm, hdiag, hnonneg, ?_, ?_⟩
  · intro x hx
    rw [q_one_sub_two hsymm hdiag x]
    linarith [lemma_5_1 hn φ x hx]
  · intro i j k hij hjk hik
    exact (lemma_5_4 hn i j k hij hjk hik 2 (by norm_num)).2 φ

private lemma isPathCPFeasible_le_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsPathCPFeasible P) (i j : Fin n) : P i j ≤ 1 := by
  have hlt : ∀ a b : Fin n, a < b → P a b ≤ 1 := by
    intro a b hab
    let x : Fin n → ℝ := fun k => (if k = a then 1 else 0) + (if k = b then 1 else 0)
    have hx : 0 ≤ x := fun k => by dsimp [x]; positivity
    have hsumx : ∑ k, x k = 2 := by
      simp_rw [x, Finset.sum_add_distrib, Fintype.sum_ite_eq']
      norm_num
    have hle : P a b ≤ ∑ k, ∑ l, if k < l then x k * x l * P k l else 0 := by
      have h0 : P a b ≤ ∑ p : Fin n × Fin n,
          if p.1 < p.2 then x p.1 * x p.2 * P p.1 p.2 else 0 :=
        le_trans (by simp [x, hab, hab.ne, hab.ne']) (Finset.single_le_sum
          (fun p _ => by
            split_ifs
            · exact mul_nonneg (mul_nonneg (hx _) (hx _)) (hP.2.2.1 _ _)
            · exact le_rfl)
          (Finset.mem_univ (a, b)))
      rwa [Fintype.sum_prod_type] at h0
    have hcop := hP.2.2.2.1 x hx
    change 0 ≤ MurtyKabadi.Reduction.Q _ x at hcop
    rw [q_one_sub_two hP.1 hP.2.1 x, hsumx] at hcop
    linarith
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hlt i j hij
  · rw [hP.2.1 i]; norm_num
  · rw [← hP.1.apply i j]; exact hlt j i hij

private lemma gammaF_le_uCPDelta {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (W : Matrix (Fin n) (Fin n) ℝ) : gammaF K hn W ≤ uCPDelta W := by
  have hbdd : BddAbove {v : ℝ | ∃ P : Matrix (Fin n) (Fin n) ℝ, IsPathCPFeasible P ∧
      v = ∑ i, ∑ j, if i < j then W i j * P i j else 0} := by
    refine ⟨∑ i, ∑ j, if i < j then |W i j| else 0, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · calc W i j * P i j ≤ |W i j| * P i j := mul_le_mul_of_nonneg_right (le_abs_self _) (hP.2.2.1 i j)
        _ ≤ |W i j| * 1 := mul_le_mul_of_nonneg_left (isPathCPFeasible_le_one hP i j) (abs_nonneg _)
        _ = |W i j| := mul_one _
    · exact le_rfl
  refine ciSup_le fun φ => le_csSup hbdd ⟨specWeight φ, specWeight_isPathCPFeasible hn φ, rfl⟩

private lemma uCPDelta_le_uCP_and_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : IsWeightMatrix W) :
    uCPDelta W ≤ uCP W ∧ uCP W ≤ ∑ i, ∑ j, if i < j then W i j else 0 := by
  let S_cp : Set ℝ := {c : ℝ | ∃ Z : Matrix (Fin n) (Fin n) ℝ,
    IsCompletelyPositive Z ∧ (∀ i j, i < j → W i j ≤ Z i j) ∧ c = ∑ i, ∑ j, Z i j}
  let f : Fin n × Fin n → Fin n → ℝ := fun p k =>
    if p.1 < p.2 ∧ (k = p.1 ∨ k = p.2) then Real.sqrt (W p.1 p.2) else 0
  let b : Fin (n * n) → Fin n → ℝ := fun nu => f (finProdFinEquiv.symm nu)
  have hb_nn : ∀ nu i, 0 ≤ b nu i := fun nu i => by dsimp [b, f]; split_ifs <;> positivity
  let Z0 : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑ nu, b nu i * b nu j
  have hZ0_cp : IsCompletelyPositive Z0 := ⟨n * n, b, hb_nn, rfl⟩
  have hZ0_cov : ∀ i j, i < j → W i j ≤ Z0 i j := fun i j hij => by
    rw [show Z0 i j = ∑ p : Fin n × Fin n, f p i * f p j from
      Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl]
    exact le_trans (by simp [f, hij, Real.mul_self_sqrt (hW.2.2 i j)])
      (Finset.single_le_sum (fun p _ => mul_nonneg (by dsimp [f]; split_ifs <;> positivity)
        (by dsimp [f]; split_ifs <;> positivity)) (Finset.mem_univ (i, j)))
  have hZ0_sum : ∑ i, ∑ j, Z0 i j = 4 * ∑ i, ∑ j, if i < j then W i j else 0 := by
    rw [show (∑ i, ∑ j, Z0 i j) = ∑ i, ∑ j, ∑ nu, b nu i * b nu j from rfl,
      sum_outer_prod b,
      Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin n × Fin n => (∑ k, f p k) ^ 2)
        (fun _ => rfl),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · have hs : ∑ k : Fin n, f (i, j) k = 2 * Real.sqrt (W i j) := by
        have hite : ∀ k : Fin n, f (i, j) k =
            (if k = i then Real.sqrt (W i j) else 0) +
            (if k = j then Real.sqrt (W i j) else 0) := fun k => by
          dsimp [f]
          by_cases hki : k = i
          · subst hki; simp [hij, hij.ne]
          · by_cases hkj : k = j
            · subst hkj; simp [hij, hij.ne']
            · simp [hki, hkj]
        simp_rw [hite, Finset.sum_add_distrib, Fintype.sum_ite_eq']
        ring
      rw [hs, if_pos hij, mul_pow]
      norm_num
      rw [Real.sq_sqrt (hW.2.2 i j)]
    · have h0 : ∀ k : Fin n, f (i, j) k = 0 := fun k => if_neg fun h => hij h.1
      simp_rw [h0, Finset.sum_const_zero]
      simp [if_neg hij]
  have hS_cp_ne : S_cp.Nonempty := ⟨_, Z0, hZ0_cp, hZ0_cov, rfl⟩
  have hS_cp_bdd : BddBelow S_cp := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Z, ⟨t, β, hβ, rfl⟩, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun nu _ => mul_nonneg (hβ nu i) (hβ nu j)
  have h_le_sum : uCP W ≤ ∑ i, ∑ j, if i < j then W i j else 0 := by
    have hinf : sInf S_cp ≤ ∑ i, ∑ j, Z0 i j := csInf_le hS_cp_bdd ⟨Z0, hZ0_cp, hZ0_cov, rfl⟩
    rw [hZ0_sum] at hinf
    change (1 / 4 : ℝ) * sInf S_cp ≤ _
    linarith
  refine ⟨?_, h_le_sum⟩
  have hS_delta_ne : {v : ℝ | ∃ P : Matrix (Fin n) (Fin n) ℝ, IsPathCPFeasible P ∧
      v = ∑ i, ∑ j, if i < j then W i j * P i j else 0}.Nonempty := by
    refine ⟨0, 0, ⟨Matrix.transpose_zero, fun _ => rfl, fun _ _ => le_rfl, ?_,
      fun _ _ _ _ _ _ => by simp⟩, by simp⟩
    intro x _
    rw [q_one_sub_two Matrix.transpose_zero (fun _ => rfl) x]
    simp [sq_nonneg]
  refine csSup_le hS_delta_ne ?_
  rintro _ ⟨P, hP, rfl⟩
  change _ ≤ (1 / 4 : ℝ) * sInf S_cp
  have h4 : 4 * (∑ i, ∑ j, if i < j then W i j * P i j else 0) ≤ sInf S_cp := by
    refine le_csInf hS_cp_ne ?_
    rintro _ ⟨Z, ⟨t, β, hβ, rfl⟩, hcov, rfl⟩
    have hq_nu : ∀ nu : Fin t,
        4 * (∑ i, ∑ j, if i < j then β nu i * β nu j * P i j else 0) ≤
        (∑ i, β nu i) ^ 2 := fun nu => by
      have h0 := hP.2.2.2.1 (β nu) (hβ nu)
      change 0 ≤ MurtyKabadi.Reduction.Q _ (β nu) at h0
      rw [q_one_sub_two hP.1 hP.2.1 (β nu)] at h0
      linarith
    have hsum_q := Finset.sum_le_sum fun nu (_ : nu ∈ Finset.univ) => hq_nu nu
    rw [← Finset.mul_sum, ← sum_outer_prod β] at hsum_q
    have hswap : ∑ nu : Fin t, ∑ i : Fin n, ∑ j : Fin n,
          (if i < j then β nu i * β nu j * P i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j then (∑ nu : Fin t, β nu i * β nu j) * P i j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp_rw [if_pos hij, ← Finset.sum_mul]
      · simp [hij]
    have hmono : ∑ i, ∑ j, (if i < j then W i j * P i j else 0) ≤
        ∑ i, ∑ j, (if i < j then (∑ nu : Fin t, β nu i * β nu j) * P i j else 0) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        split_ifs with hij
        · exact mul_le_mul_of_nonneg_right (hcov i j hij) (hP.2.2.1 i j)
        · exact le_rfl
    rw [hswap] at hsum_q
    linarith
  linarith

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsWeightMatrix W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (maxCut (logWeight Q) ≤ Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) ∧
      Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) ≤ uCPDelta (logWeight Q)) ∧
    (maxCut W ≤ gammaF K (by omega) W ∧ gammaF K (by omega) W ≤ uCPDelta W) ∧
    (uCPDelta W ≤ uCP W ∧
      uCP W ≤ ∑ i, ∑ j, if i < j then W i j else 0) ∧
    (maxCut (G.adjMatrix ℝ) ≤
        Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim G 2))) ∧
      Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim G 2))) ≤
        uCPDelta (G.adjMatrix ℝ)) := by
  have hn1 : 1 < n := by omega
  have hQ_eq := (lemma_2_28 (K := K) hn1).1 Q hQ
  have hG_eq := (lemma_2_28 (K := K) hn1).2.1 G
  refine ⟨⟨((proposition_A_4 (K := K) hn1).1 Q hQ).1, ?_⟩,
    ⟨GraphTensorCP_maxCut_le_gammaF hn1 W hW, gammaF_le_uCPDelta hn1 W⟩,
    uCPDelta_le_uCP_and_sum W hW,
    ⟨((proposition_A_4 (K := K) hn1).2.1 G).1.trans_eq hG_eq, ?_⟩⟩
  · rw [← hQ_eq]
    exact gammaF_le_uCPDelta hn1 (logWeight Q)
  · rw [← hG_eq]
    exact gammaF_le_uCPDelta hn1 (G.adjMatrix ℝ)
