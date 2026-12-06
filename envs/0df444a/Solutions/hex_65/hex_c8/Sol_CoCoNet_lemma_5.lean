-- Prove2me | solution 1 for CoCoNet.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:03:57.878292+00:00
-- url     : https://prove2.me/submissions/9f2ced1d-8297-4b26-9247-a538d8a4fe09

import Mathlib
import Definitions.hex_74.hex_1f.Def_CoCoNet_IsAdmissible
import Definitions.hex_88.hex_c9.Def_CoCoNet_Lmat

open Matrix

namespace CoCoNetL5

/-- Min-coordinate argument: for a Z-matrix with positive column sums, `Aᵀx ≥ 0` forces `x ≥ 0`. -/
lemma zmat_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hcol : ∀ j, 0 < ∑ i, A i j)
    (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ ∑ i, A i j * x i) (i : Fin n) : 0 ≤ x i := by
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ x ⟨i, Finset.mem_univ _⟩
  have key : ∑ l, A l k * x l ≤ ∑ l, A l k * x k := by
    apply Finset.sum_le_sum; intro l _
    by_cases hlk : l = k
    · subst hlk; rfl
    · exact mul_le_mul_of_nonpos_left (hk l (Finset.mem_univ _)) (hoff l k hlk)
  have h0 : 0 ≤ (∑ l, A l k) * x k := by rw [Finset.sum_mul]; exact (hx k).trans key
  exact ((mul_nonneg_iff_of_pos_left (hcol k)).mp h0).trans (hk i (Finset.mem_univ _))

lemma zmat_isUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hcol : ∀ j, 0 < ∑ i, A i j) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.det_transpose]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hcomp : ∀ j, ∑ i, A i j * v i = 0 := by
    intro j
    have := congrFun hv j
    simpa [mulVec, dotProduct, transpose_apply] using this
  apply hv0
  funext i
  have h1 := zmat_nonneg A hoff hcol v (fun j => (hcomp j).ge) i
  have h2 := zmat_nonneg A hoff hcol (-v) (fun j => by simp [mul_neg, Finset.sum_neg_distrib, hcomp j]) i
  simp only [Pi.neg_apply, Left.nonneg_neg_iff] at h2
  simp only [Pi.zero_apply]; linarith

lemma zmat_inv_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hcol : ∀ j, 0 < ∑ i, A i j) (i j : Fin n) :
    0 ≤ A⁻¹ i j := by
  have hu := zmat_isUnit A hoff hcol
  have hNA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hu)
  refine zmat_nonneg A hoff hcol (fun k => A⁻¹ i k) (fun l => ?_) j
  have := congrFun (congrFun hNA i) l
  rw [Matrix.mul_apply] at this
  rw [show (∑ k, A k l * A⁻¹ i k) = ∑ k, A⁻¹ i k * A k l from
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _), this, Matrix.one_apply]
  split_ifs <;> norm_num

lemma Lmat_apply {n : ℕ} (m : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (B C : Finset (Fin n)) (k i : Fin n) :
    CoCoNet.Lmat m W B C k i =
      (if k = i then 1 + CoCoNet.restrictTo B m i + CoCoNet.restrictTo C m i else 0)
        - W k i * CoCoNet.restrictTo C m i := by
  simp only [CoCoNet.Lmat, Matrix.add_apply, mul_diagonal, Matrix.sub_apply, one_apply, diagonal_apply]
  split_ifs with h
  · subst h; ring
  · ring

end CoCoNetL5

open CoCoNetL5 in
theorem solution {n : ℕ} (m : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (hadm : CoCoNet.IsAdmissible m W) :
    (IsUnit (1 - W) → ∀ i j, 0 ≤ (1 - W)⁻¹ i j) ∧
      ∀ (B C : Finset (Fin n)) (i j : Fin n),
        (i = j → 0 ≤ ((CoCoNet.Lmat m W B C)⁻¹ * (1 - W)) i j) ∧
        (i ≠ j → ((CoCoNet.Lmat m W B C)⁻¹ * (1 - W)) i j ≤ 0) := by
  have hR : ∀ (F : Finset (Fin n)) i, 0 ≤ CoCoNet.restrictTo F m i := fun F i => by
    unfold CoCoNet.restrictTo; split_ifs <;> [exact (hadm.m_pos i).le; exact le_rfl]
  refine ⟨fun hW i j => ?_, fun B C i j => ?_⟩
  · -- (a): A ε = 1 - W + ε • 1, then ε → 0⁺
    set A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun ε => 1 - W + ε • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hpos : ∀ ε : ℝ, 0 < ε → 0 ≤ (A ε)⁻¹ i j := by
      intro ε hε
      apply zmat_inv_nonneg
      · intro a b hab
        simp [A, Matrix.one_apply, hab, hadm.W_nonneg a b]
      · intro b
        have hs : ∑ a, A ε a b = 1 + ε - ∑ a, W a b := by
          simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          ring
        rw [hs]; linarith [hadm.colSum_le b]
    have hA : Continuous A := by fun_prop
    have hdet : (A 0).det ≠ 0 := by
      have : A 0 = 1 - W := by simp [A]
      rw [this]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hW).ne_zero
    have hcont : ContinuousAt (fun ε => (A ε)⁻¹ i j) 0 := by
      have he : (fun ε => (A ε)⁻¹ i j) = fun ε => ((A ε).det)⁻¹ * (A ε).adjugate i j := by
        funext ε
        rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      rw [he]
      apply ContinuousAt.mul
      · exact (hA.matrix_det.continuousAt).inv₀ hdet
      · exact ((continuous_apply_apply i j).comp hA.matrix_adjugate).continuousAt
    have hlim : Filter.Tendsto (fun ε => (A ε)⁻¹ i j) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - W)⁻¹ i j)) := by
      have : (A 0)⁻¹ i j = (1 - W)⁻¹ i j := by simp [A]
      rw [← this]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hpos ε hε)
  · -- (b)
    set L := CoCoNet.Lmat m W B C
    set b := CoCoNet.restrictTo B m
    set c := CoCoNet.restrictTo C m
    have hb : ∀ i, 0 ≤ b i := hR B
    have hc : ∀ i, 0 ≤ c i := hR C
    have hoff : ∀ k l, k ≠ l → L k l ≤ 0 := by
      intro k l hkl
      simp only [L, Lmat_apply, hkl, if_false]
      nlinarith [hadm.W_nonneg k l, hc l]
    have hcolL : ∀ l, 1 + b l ≤ ∑ k, L k l := by
      intro l
      have : ∑ k, L k l = 1 + b l + c l * (1 - ∑ k, W k l) := by
        simp only [L, Lmat_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          if_true, ← Finset.sum_mul]
        ring
      rw [this]; nlinarith [hc l, hadm.colSum_le l]
    have hcol : ∀ l, 0 < ∑ k, L k l := fun l => by linarith [hcolL l, hb l]
    have hN : ∀ k l, 0 ≤ L⁻¹ k l := zmat_inv_nonneg L hoff hcol
    have hdetL := (Matrix.isUnit_iff_isUnit_det L).mp (zmat_isUnit L hoff hcol)
    have hNL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hdetL
    have hLN : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hdetL
    -- column sums: Σ_k (1 + b_k) N k l ≤ 1
    have hcs : ∀ l, ∑ k, (1 + b k) * L⁻¹ k l ≤ 1 := by
      intro l
      calc ∑ k, (1 + b k) * L⁻¹ k l ≤ ∑ k, (∑ a, L a k) * L⁻¹ k l :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hcolL k) (hN k l)
        _ = ∑ a, (L * L⁻¹) a l := by
            simp only [Finset.sum_mul, Matrix.mul_apply]; exact Finset.sum_comm
        _ = 1 := by simp [hLN, Matrix.one_apply]
    have hsingle : ∀ k l, (1 + b k) * L⁻¹ k l ≤ 1 := fun k l =>
      (Finset.single_le_sum (f := fun k => (1 + b k) * L⁻¹ k l)
        (fun k _ => mul_nonneg (by linarith [hb k]) (hN k l)) (Finset.mem_univ k)).trans (hcs l)
    have hM : (L⁻¹ * (1 - W)) i j = L⁻¹ i j - ∑ k, L⁻¹ i k * W k j := by
      simp [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply]
    have hrow : L⁻¹ i j * (1 + b j + c j) - c j * ∑ k, L⁻¹ i k * W k j = if i = j then 1 else 0 := by
      have := congrFun (congrFun hNL i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      rw [← this]
      simp only [L, Lmat_apply, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    have hWs : ∑ k, L⁻¹ i k * W k j ≥ 0 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hN i k) (hadm.W_nonneg k j)
    rw [hM]
    by_cases hjC : j ∈ C
    · have hcj : c j = m j := by simp [c, CoCoNet.restrictTo, hjC]
      have hmj := hadm.m_pos j
      -- c_j * M i j = δ_ij - (1 + b_j) N i j
      have key : c j * (L⁻¹ i j - ∑ k, L⁻¹ i k * W k j) = (if i = j then 1 else 0) - (1 + b j) * L⁻¹ i j := by
        rw [← hrow]; ring
      rw [hcj] at key
      constructor
      · rintro rfl
        simp only [if_true] at key
        have h1 := hsingle i i
        have : 0 ≤ m i * (L⁻¹ i i - ∑ k, L⁻¹ i k * W k i) := by rw [key]; linarith
        exact (mul_nonneg_iff_of_pos_left hmj).mp this
      · intro hij
        simp only [hij, if_false] at key
        have : m j * (L⁻¹ i j - ∑ k, L⁻¹ i k * W k j) ≤ 0 := by
          rw [key]; nlinarith [hN i j, hb j]
        by_contra hcon; push_neg at hcon
        nlinarith
    · have hcj : c j = 0 := by simp [c, CoCoNet.restrictTo, hjC]
      rw [hcj] at hrow
      simp only [add_zero, zero_mul, sub_zero] at hrow
      constructor
      · rintro rfl
        simp only [if_true] at hrow
        -- (1 + b_i) Σ_k N i k W k i ≤ Σ_k W k i ≤ 1 = (1 + b_i) N i i
        have h1 : (1 + b i) * ∑ k, L⁻¹ i k * W k i ≤ 1 := by
          rw [Finset.mul_sum]
          calc ∑ k, (1 + b i) * (L⁻¹ i k * W k i) ≤ ∑ k, W k i :=
                Finset.sum_le_sum fun k _ => by
                  have := hsingle i k
                  calc (1 + b i) * (L⁻¹ i k * W k i) = ((1 + b i) * L⁻¹ i k) * W k i := by ring
                    _ ≤ 1 * W k i := mul_le_mul_of_nonneg_right this (hadm.W_nonneg k i)
                    _ = W k i := one_mul _
            _ ≤ 1 := hadm.colSum_le i
        have hbi := hb i
        nlinarith
      · intro hij
        simp only [hij, if_false] at hrow
        have hbj := hb j
        have : L⁻¹ i j = 0 := by
          rcases mul_eq_zero.mp hrow with h | h
          · exact h
          · linarith
        linarith
