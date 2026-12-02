-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.dieker_gao_cqlf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:23:10.641045+00:00
-- url     : https://prove2.me/submissions/c63657ed-63a9-4f5a-bd0a-057b5705e77c

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_08.hex_b5.Def_GPhNGIDiffusion_EMError_Lyapunov


open GPhNGIDiffusion.EMError Matrix

namespace CQ

variable {d : ℕ}

lemma row_eq (P : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) (k : Fin d) :
    ((1 - P) *ᵥ y) k = y k - ∑ j, P k j * y j := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]; rfl

lemma row_eqT (P : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) (k : Fin d) :
    ((1 - Pᵀ) *ᵥ y) k = y k - ∑ j, P j k * y j := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]; rfl

/-- Minimum principle: if `P ≥ 0` has row sums `≤ 1` and `I − P` is invertible, then
`(I − P) y = b ≥ 0` forces `y ≥ 0`. -/
lemma maxprin (P : Matrix (Fin d) (Fin d) ℝ) (hP0 : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j ≤ 1) (hdet : IsUnit (1 - P).det) (y b : Fin d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hy : (1 - P) *ᵥ y = b) : ∀ i, 0 ≤ y i := by
  by_contra hneg
  push Not at hneg
  obtain ⟨i0, hi0⟩ := hneg
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ y ⟨i0, Finset.mem_univ _⟩
  set m := y k0 with hm
  have hmneg : m < 0 := lt_of_le_of_lt (hk0 i0 (Finset.mem_univ _)) hi0
  have hge : ∀ j, m ≤ y j := fun j => hk0 j (Finset.mem_univ _)
  have hrowEq : ∀ k, y k - ∑ j, P k j * y j = b k := by
    intro k
    rw [← row_eq]; exact congrFun hy k
  have key : ∀ k, y k = m → (∀ j, P k j * (y j - m) = 0) ∧ ∑ j, P k j = 1 := by
    intro k hk
    have h1 := hrowEq k
    have hsplit : ∑ j, P k j * y j = ∑ j, P k j * (y j - m) + m * ∑ j, P k j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; ext j; ring
    have hnn : ∀ j, 0 ≤ P k j * (y j - m) := fun j => mul_nonneg (hP0 k j) (by linarith [hge j])
    have hS : 0 ≤ ∑ j, P k j * (y j - m) := Finset.sum_nonneg fun j _ => hnn j
    have hT : 0 ≤ m * (∑ j, P k j - 1) :=
      mul_nonneg_of_nonpos_of_nonpos hmneg.le (by linarith [hrow k])
    have hb' := hb k
    have hmm : m * ∑ j, P k j = m * (∑ j, P k j - 1) + m := by ring
    have hsum0 : ∑ j, P k j * (y j - m) = 0 := by linarith
    have hT0 : m * (∑ j, P k j - 1) = 0 := by linarith
    refine ⟨fun j => ?_, ?_⟩
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hsum0 j (Finset.mem_univ _)
    · rcases mul_eq_zero.mp hT0 with h | h
      · exact absurd h hmneg.ne
      · linarith
  have hoff : ∀ i, y i = m → ∀ j, ¬ y j = m → (1 - P) i j = 0 := by
    intro i hi j hj
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have h0 := (key i hi).1 j
    have hne : y j - m ≠ 0 := sub_ne_zero.mpr hj
    have hP : P i j = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h hne
    simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hP]
  have hblock := Matrix.twoBlockTriangular_det' (1 - P) (fun i => y i = m) hoff
  have hdet0 : (toSquareBlockProp (1 - P) (fun i => y i = m)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨k0, rfl⟩
      simp at this
    · funext k
      obtain ⟨k, hk⟩ := k
      simp only [Matrix.mulVec, dotProduct, toSquareBlockProp, toBlock_apply, mul_one,
        Pi.zero_apply]
      have htot := Fintype.sum_subtype_add_sum_subtype (fun j => y j = m)
        (fun j => (1 - P) k j)
      have h2 : ∑ j : {j // ¬ y j = m}, (1 - P) k j = 0 :=
        Finset.sum_eq_zero fun j _ => hoff k hk j j.2
      have h3 : ∑ j, (1 - P) k j = 0 := by
        simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
        linarith [(key k hk).2]
      rw [h2, add_zero, h3] at htot
      exact htot
  rw [hblock, hdet0, zero_mul] at hdet
  exact not_isUnit_zero hdet

lemma ge_of_eq (P : Matrix (Fin d) (Fin d) ℝ) (hP0 : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j ≤ 1) (hdet : IsUnit (1 - P).det) (y b : Fin d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hy : (1 - P) *ᵥ y = b) : ∀ i, b i ≤ y i := by
  have hy0 := maxprin P hP0 hrow hdet y b hb hy
  intro i
  have := congrFun hy i
  rw [row_eq] at this
  have : 0 ≤ ∑ j, P i j * y j := Finset.sum_nonneg fun j _ => mul_nonneg (hP0 i j) (hy0 j)
  linarith

lemma inv_entry_nonneg (P : Matrix (Fin d) (Fin d) ℝ) (hP0 : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j ≤ 1) (hdet : IsUnit (1 - P).det) : ∀ i j, 0 ≤ (1 - P)⁻¹ i j := by
  intro i j
  have h := maxprin P hP0 hrow hdet ((1 - P)⁻¹ *ᵥ Pi.single j 1) (Pi.single j 1)
    (fun k => by by_cases hk : k = j <;> simp [hk])
    (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- Transposed version: `(I − P′) y = b ≥ 0` forces `y ≥ b`. -/
lemma ge_of_eqT (P : Matrix (Fin d) (Fin d) ℝ) (hP0 : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j ≤ 1) (hdet : IsUnit (1 - P).det) (y b : Fin d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hy : (1 - Pᵀ) *ᵥ y = b) : ∀ i, b i ≤ y i := by
  have hT : (1 - Pᵀ) = (1 - P)ᵀ := by rw [transpose_sub, transpose_one]
  have hdetT : IsUnit (1 - P)ᵀ.det := by rw [det_transpose]; exact hdet
  have hyb : y = ((1 - P)⁻¹)ᵀ *ᵥ b := by
    rw [← hy, hT, Matrix.mulVec_mulVec, transpose_nonsing_inv, Matrix.nonsing_inv_mul _ hdetT,
      Matrix.one_mulVec]
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i
    rw [hyb]
    simp only [Matrix.mulVec, dotProduct, transpose_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (inv_entry_nonneg P hP0 hrow hdet j i) (hb j)
  intro i
  have := congrFun hy i
  rw [row_eqT] at this
  have : 0 ≤ ∑ j, P j i * y j := Finset.sum_nonneg fun j _ => mul_nonneg (hP0 j i) (hy0 j)
  linarith

/-! ### The model -/

variable (M : Model d)

lemma R_apply (i j : Fin d) : M.R i j = ((1 : Matrix (Fin d) (Fin d) ℝ) i j - M.P j i) * M.v j := by
  simp [Model.R, Matrix.mul_diagonal, Matrix.sub_apply, transpose_apply]

lemma R_offdiag {i j : Fin d} (h : i ≠ j) : M.R i j ≤ 0 := by
  rw [R_apply, Matrix.one_apply_ne h, zero_sub, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (M.hP_nonneg j i) (M.hv j).le)

lemma R_colsum (j : Fin d) : 0 ≤ ∑ i, M.R i j := by
  simp only [R_apply, ← Finset.sum_mul, Finset.sum_sub_distrib, Matrix.one_apply,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact mul_nonneg (by linarith [M.hP_rowsum j]) (M.hv j).le

lemma R_det : IsUnit M.R.det := by
  have h1 : (1 - M.Pᵀ) = (1 - M.P)ᵀ := by rw [transpose_sub, transpose_one]
  rw [Model.R, det_mul, h1, det_transpose, det_diagonal]
  refine M.hP_inv.mul (isUnit_iff_ne_zero.mpr ?_)
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (M.hv i).ne'

lemma RT_det : IsUnit M.Rᵀ.det := by rw [det_transpose]; exact R_det M

/-- `R z = b ≥ 0` forces `v_i z_i ≥ b_i`. -/
lemma R_solve_ge (z b : Fin d → ℝ) (hb : ∀ i, 0 ≤ b i) (hz : M.R *ᵥ z = b) :
    ∀ i, b i ≤ M.v i * z i := by
  have := ge_of_eqT M.P M.hP_nonneg M.hP_rowsum M.hP_inv (fun i => M.v i * z i) b hb (by
    rw [← hz, Model.R, ← Matrix.mulVec_mulVec]
    congr 1; funext i; simp [Matrix.mulVec_diagonal])
  exact this

noncomputable def xv : Fin d → ℝ := M.R⁻¹ *ᵥ M.p
noncomputable def av : Fin d → ℝ := M.R⁻¹ *ᵥ (fun _ => 1)
noncomputable def uv : Fin d → ℝ := (M.Rᵀ)⁻¹ *ᵥ (fun _ => 1)

lemma R_xv : M.R *ᵥ xv M = M.p := by
  rw [xv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (R_det M), Matrix.one_mulVec]

lemma R_av : M.R *ᵥ av M = fun _ => 1 := by
  rw [av, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (R_det M), Matrix.one_mulVec]

lemma RT_uv : M.Rᵀ *ᵥ uv M = fun _ => 1 := by
  rw [uv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (RT_det M), Matrix.one_mulVec]

lemma xv_nonneg (i : Fin d) : 0 ≤ xv M i := by
  have h := R_solve_ge M (xv M) M.p M.hp_nonneg (R_xv M) i
  have h2 := M.hp_nonneg i
  by_contra hneg
  push Not at hneg
  have : M.v i * xv M i < 0 := mul_neg_of_pos_of_neg (M.hv i) hneg
  linarith

lemma av_pos (i : Fin d) : 0 < av M i := by
  have h := R_solve_ge M (av M) (fun _ => 1) (fun _ => zero_le_one) (R_av M) i
  by_contra hneg
  push Not at hneg
  have : M.v i * av M i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (M.hv i).le hneg
  linarith

lemma uv_pos (i : Fin d) : 0 < uv M i := by
  have hRT : M.Rᵀ = diagonal M.v * (1 - M.P) := by
    rw [Model.R, transpose_mul, diagonal_transpose, transpose_sub, transpose_one, transpose_transpose]
  have hy : (1 - M.P) *ᵥ uv M = fun i => (M.v i)⁻¹ := by
    have h := RT_uv M
    rw [hRT, ← Matrix.mulVec_mulVec] at h
    funext k
    have hk := congrFun h k
    simp only [Matrix.mulVec_diagonal] at hk
    field_simp [(M.hv k).ne']
    linarith
  have := ge_of_eq M.P M.hP_nonneg M.hP_rowsum M.hP_inv (uv M) (fun i => (M.v i)⁻¹)
    (fun i => (inv_pos.mpr (M.hv i)).le) hy i
  exact lt_of_lt_of_le (inv_pos.mpr (M.hv i)) this

/-- Rows of `R` indexed by unreachable phases vanish on reachable columns, and `p` vanishes there. -/
lemma R_BA {i j : Fin d} (hi : xv M i = 0) (hj : xv M j ≠ 0) : M.R i j = 0 := by
  have h := congrFun (R_xv M) i
  simp only [Matrix.mulVec, dotProduct] at h
  have hnp : ∀ k ∈ Finset.univ, M.R i k * xv M k ≤ 0 := by
    intro k _
    by_cases hk : i = k
    · subst hk; simp [hi]
    · exact mul_nonpos_of_nonpos_of_nonneg (R_offdiag M hk) (xv_nonneg M k)
  have hs : ∑ k, M.R i k * xv M k = 0 := by
    have h1 : ∑ k, M.R i k * xv M k ≤ 0 := Finset.sum_nonpos hnp
    linarith [M.hp_nonneg i]
  have := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp hs j (Finset.mem_univ _)
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h hj

lemma p_B {i : Fin d} (hi : xv M i = 0) : M.p i = 0 := by
  have h := congrFun (R_xv M) i
  simp only [Matrix.mulVec, dotProduct] at h
  have : ∀ k, M.R i k * xv M k = 0 := by
    intro k
    by_cases hk : xv M k = 0
    · simp [hk]
    · simp [R_BA M hi hk]
  simp only [this, Finset.sum_const_zero] at h
  exact h.symm

end CQ


open GPhNGIDiffusion.EMError Matrix
open scoped RealInnerProductSpace

namespace CQ

variable {d : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def ML (A : Matrix (Fin d) (Fin d) ℝ) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A

lemma ML_apply (A : Matrix (Fin d) (Fin d) ℝ) (w : E d) :
    ML A w = WithLp.toLp 2 (A *ᵥ WithLp.ofLp w) := rfl

lemma ML_coord (A : Matrix (Fin d) (Fin d) ℝ) (w : E d) (i : Fin d) :
    ML A w i = ∑ j, A i j * w j := rfl

lemma inner_ML (A : Matrix (Fin d) (Fin d) ℝ) (u w : E d) :
    ⟪u, ML A w⟫ = WithLp.ofLp u ⬝ᵥ (A *ᵥ WithLp.ofLp w) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [ML]

lemma inner_eq_sum (u w : E d) : ⟪u, w⟫ = ∑ i, u i * w i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [dotProduct]

lemma inner_ML_sum (A : Matrix (Fin d) (Fin d) ℝ) (u w : E d) :
    ⟪u, ML A w⟫ = ∑ i, ∑ j, u i * A i j * w j := by
  rw [inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ML_coord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma ML_mul (A B : Matrix (Fin d) (Fin d) ℝ) (w : E d) : ML (A * B) w = ML A (ML B w) := by
  simp [ML_apply, Matrix.mulVec_mulVec]

lemma ML_add (A B : Matrix (Fin d) (Fin d) ℝ) (w : E d) : ML (A + B) w = ML A w + ML B w := by
  simp [ML_apply, Matrix.add_mulVec]

lemma ML_sub (A B : Matrix (Fin d) (Fin d) ℝ) (w : E d) : ML (A - B) w = ML A w - ML B w := by
  simp [ML_apply, Matrix.sub_mulVec]

lemma ML_smul (t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (w : E d) : ML (t • A) w = t • ML A w := by
  simp [ML_apply, Matrix.smul_mulVec]

lemma ML_one (w : E d) : ML 1 w = w := by simp [ML_apply]

lemma inner_ML_transpose (A : Matrix (Fin d) (Fin d) ℝ) (u w : E d) :
    ⟪u, ML Aᵀ w⟫ = ⟪ML A u, w⟫ := by
  rw [inner_ML, real_inner_comm, inner_ML, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [dotProduct_comm]

lemma quad_eq_inner (A : Matrix (Fin d) (Fin d) ℝ) (z : E d) :
    star (WithLp.ofLp z) ⬝ᵥ (A *ᵥ WithLp.ofLp z) = ⟪z, ML A z⟫ := by
  rw [inner_ML]; simp

lemma inner_ML_le (A : Matrix (Fin d) (Fin d) ℝ) (u w : E d) :
    |⟪u, ML A w⟫| ≤ ‖ML A‖ * (‖u‖ * ‖w‖) := by
  calc |⟪u, ML A w⟫| ≤ ‖u‖ * ‖ML A w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖ML A‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((ML A).le_opNorm w) (norm_nonneg _)
    _ = ‖ML A‖ * (‖u‖ * ‖w‖) := by ring

lemma exists_pos_lower (f : Fin d → ℝ) (hf : ∀ i, 0 < f i) : ∃ c > 0, ∀ i, c ≤ f i := by
  rcases (Finset.univ : Finset (Fin d)).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun i => absurd (Finset.mem_univ i) (by simp [h])⟩
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ f h
    exact ⟨f i0, hf i0, fun i => hi0 i (Finset.mem_univ _)⟩

lemma exists_upper (f : Fin d → ℝ) : ∃ C > 0, ∀ i, f i ≤ C := by
  refine ⟨∑ i, |f i| + 1, by positivity, fun i => ?_⟩
  have : |f i| ≤ ∑ i, |f i| :=
    Finset.single_le_sum (f := fun i => |f i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  linarith [le_abs_self (f i)]

/-! ### The Z-matrix identity -/

lemma zmat_identity (m : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    ∑ i, ∑ j, m i j * w i * w j = (1 / 2) * ∑ i, ((∑ j, m i j) + ∑ j, m j i) * w i ^ 2
      + (1 / 2) * ∑ i, ∑ j, (-m i j) * (w i - w j) ^ 2 := by
  have h : ∀ i j, m i j * w i * w j = (1 / 2) * (m i j * w i ^ 2) + (1 / 2) * (m i j * w j ^ 2)
      + (1 / 2) * ((-m i j) * (w i - w j) ^ 2) := by intro i j; ring
  have hA : ∑ i, ∑ j, m i j * w i ^ 2 = ∑ i, (∑ j, m i j) * w i ^ 2 := by
    simp [Finset.sum_mul]
  have hB : ∑ i, ∑ j, m i j * w j ^ 2 = ∑ i, (∑ j, m j i) * w i ^ 2 := by
    rw [Finset.sum_comm]; simp [Finset.sum_mul]
  have hC : ∑ i, ((∑ j, m i j) + ∑ j, m j i) * w i ^ 2
      = ∑ i, (∑ j, m i j) * w i ^ 2 + ∑ i, (∑ j, m j i) * w i ^ 2 := by
    rw [← Finset.sum_add_distrib]; congr 1; ext i; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hA, hB, hC]; ring

lemma zmat_last_nonneg (m : Matrix (Fin d) (Fin d) ℝ) (hm : ∀ i j, i ≠ j → m i j ≤ 0)
    (w : Fin d → ℝ) : 0 ≤ ∑ i, ∑ j, (-m i j) * (w i - w j) ^ 2 := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · exact mul_nonneg (by linarith [hm i j hij]) (sq_nonneg _)

/-! ### Positivity of the reachable block -/

variable (M : Model d)

noncomputable def Xi : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => (xv M i)⁻¹

lemma core_sum (z : E d) :
    ⟪z, ML (Xi M * M.R) z⟫ = ∑ i, ∑ j, z i * (xv M i)⁻¹ * M.R i j * z j := by
  rw [inner_ML_sum]
  simp only [Xi, Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma core_pos (z : E d) (hz : ∀ i, xv M i = 0 → z i = 0) (hne : z ≠ 0) :
    0 < ⟪z, ML (Xi M * M.R) z⟫ := by
  rw [core_sum]
  set x := xv M with hxdef
  set ω : Fin d → ℝ := fun i => z i * (x i)⁻¹ with hω
  have hzω : ∀ j, z j = ω j * x j := by
    intro j
    by_cases hj : x j = 0
    · simp [hz j hj, hj]
    · simp only [hω]; field_simp
  set m : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => M.R i j * x j with hm
  have hsum : ∑ i, ∑ j, z i * (x i)⁻¹ * M.R i j * z j = ∑ i, ∑ j, m i j * ω i * ω j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hzω j]; simp only [hm, hω, Matrix.of_apply]; ring
  have hrow : ∀ i, ∑ j, m i j = M.p i := by
    intro i
    have := congrFun (R_xv M) i
    simpa [hm, Matrix.mulVec, dotProduct] using this
  have hcol : ∀ i, 0 ≤ ∑ j, m j i := by
    intro i
    simp only [hm, Matrix.of_apply, ← Finset.sum_mul]
    exact mul_nonneg (R_colsum M i) (xv_nonneg M i)
  have hoff : ∀ i j, i ≠ j → m i j ≤ 0 := by
    intro i j hij
    simp only [hm, Matrix.of_apply]
    exact mul_nonpos_of_nonpos_of_nonneg (R_offdiag M hij) (xv_nonneg M j)
  rw [hsum, zmat_identity]
  have hfirst : ∀ i, 0 ≤ ((∑ j, m i j) + ∑ j, m j i) * ω i ^ 2 := by
    intro i; rw [hrow]; exact mul_nonneg (by linarith [M.hp_nonneg i, hcol i]) (sq_nonneg _)
  have hF : 0 ≤ ∑ i, ((∑ j, m i j) + ∑ j, m j i) * ω i ^ 2 :=
    Finset.sum_nonneg fun i _ => hfirst i
  have hL := zmat_last_nonneg m hoff ω
  by_contra hle
  push Not at hle
  have hF0 : ∑ i, ((∑ j, m i j) + ∑ j, m j i) * ω i ^ 2 = 0 := by linarith
  have hL0 : ∑ i, ∑ j, (-m i j) * (ω i - ω j) ^ 2 = 0 := by linarith
  -- consequences
  have hpω : ∀ i, M.p i * ω i = 0 := by
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hfirst i)).mp hF0 i
      (Finset.mem_univ _)
    rw [hrow] at h0
    have hpi := M.hp_nonneg i
    have hci := hcol i
    have : M.p i * ω i ^ 2 = 0 := by
      have h1 : 0 ≤ M.p i * ω i ^ 2 := mul_nonneg hpi (sq_nonneg _)
      have h2 : 0 ≤ (∑ j, m j i) * ω i ^ 2 := mul_nonneg hci (sq_nonneg _)
      nlinarith
    rcases mul_eq_zero.mp this with h | h
    · simp [h]
    · simp [pow_eq_zero_iff (two_ne_zero) |>.mp h]
  have hmω : ∀ i j, m i j * ω j = m i j * ω i := by
    intro i j
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, (-m i j) * (ω i - ω j) ^ 2 := by
      intro i _
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · exact mul_nonneg (by linarith [hoff i j hij]) (sq_nonneg _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hL0 i (Finset.mem_univ _)
    have hnn2 : ∀ j ∈ Finset.univ, 0 ≤ (-m i j) * (ω i - ω j) ^ 2 := by
      intro j _
      by_cases hij : i = j
      · subst hij; simp
      · exact mul_nonneg (by linarith [hoff i j hij]) (sq_nonneg _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hi j (Finset.mem_univ _)
    rcases mul_eq_zero.mp hij with h | h
    · have : m i j = 0 := by linarith
      simp [this]
    · have : ω i = ω j := by
        have := pow_eq_zero_iff (two_ne_zero) |>.mp h
        linarith
      rw [this]
  -- R z = 0
  have hRz : M.R *ᵥ WithLp.ofLp z = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    calc ∑ j, M.R i j * WithLp.ofLp z j = ∑ j, m i j * ω j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          change M.R i j * z j = _
          rw [hzω j]; simp only [hm, Matrix.of_apply]; ring
      _ = ∑ j, m i j * ω i := Finset.sum_congr rfl fun j _ => hmω i j
      _ = M.p i * ω i := by rw [← Finset.sum_mul, hrow]
      _ = 0 := hpω i
  apply hne
  have : WithLp.ofLp z = 0 := by
    have h := congrArg (fun v => M.R⁻¹ *ᵥ v) hRz
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (R_det M), Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    exact h
  have h2 := congrArg (WithLp.toLp 2) this
  simpa using h2

end CQ


open GPhNGIDiffusion.EMError Matrix
open scoped RealInnerProductSpace

namespace CQ

variable {d : ℕ} (M : Model d)

lemma ML_diag_coord (f : Fin d → ℝ) (w : E d) (i : Fin d) : ML (diagonal f) w i = f i * w i := by
  rw [ML_coord]; simp [diagonal_apply]

/-- coercivity of the reachable block -/
lemma core_coercive : ∃ a0 > 0, ∀ w : E d, (∀ i, xv M i = 0 → w i = 0) →
    a0 * ‖w‖ ^ 2 ≤ ⟪w, ML (Xi M * M.R) w⟫ := by
  set eB : Fin d → ℝ := fun i => if xv M i = 0 then 1 else 0 with heB
  have hiff : ∀ w : E d, ML (diagonal eB) w = 0 ↔ ∀ i, xv M i = 0 → w i = 0 := by
    intro w
    constructor
    · intro h i hi
      have := congrArg (fun v : E d => v i) h
      simp only [ML_diag_coord, heB, hi, if_true, one_mul] at this
      simpa using this
    · intro h
      ext i
      rw [ML_diag_coord]
      by_cases hi : xv M i = 0
      · simp [h i hi]
      · simp [heB, hi]
  set K : Set (E d) := Metric.sphere (0 : E d) 1 ∩ {w | ML (diagonal eB) w = 0} with hK
  have hKc : IsCompact K :=
    (isCompact_sphere (0 : E d) 1).inter_right (isClosed_eq (ML _).continuous continuous_const)
  have hcont : Continuous fun z : E d => ⟪z, ML (Xi M * M.R) z⟫ := by fun_prop
  by_cases hne : K.Nonempty
  · obtain ⟨z0, hz0, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
    have hz0ne : z0 ≠ 0 := by
      intro h; have := hz0.1; rw [h, mem_sphere_iff_norm] at this; simp at this
    have hpos := core_pos M z0 ((hiff z0).mp hz0.2) hz0ne
    refine ⟨_, hpos, fun z hz => ?_⟩
    by_cases hz0' : z = 0
    · subst hz0'; simp
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0'
      set w := ‖z‖⁻¹ • z with hw
      have hwK : w ∈ K := by
        refine ⟨?_, ?_⟩
        · rw [mem_sphere_iff_norm, sub_zero, hw, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hn.ne']
        · show ML (diagonal eB) w = 0
          rw [hw, map_smul, (hiff z).mpr hz, smul_zero]
      have hle := hmin hwK
      have hzw : z = ‖z‖ • w := by rw [hw, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have : ⟪z, ML (Xi M * M.R) z⟫ = ‖z‖ ^ 2 * ⟪w, ML (Xi M * M.R) w⟫ := by
        conv_lhs => rw [hzw]
        rw [map_smul, inner_smul_left, inner_smul_right]; simp; ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ ‖z‖ ^ 2)
      linarith
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    have : z = 0 := by
      by_contra hz0
      apply hne
      refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
      · rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_pos_iff.mpr hz0).ne']
      · show ML (diagonal eB) (‖z‖⁻¹ • z) = 0
        rw [map_smul, (hiff z).mpr hz, smul_zero]
    subst this; simp

noncomputable def Lam : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => uv M i / av M i

/-- the diagonal Lyapunov matrix `Λ = diag(u_i / a_i)` -/
lemma lam_coercive : ∃ γ > 0, ∀ w : E d, γ * ‖w‖ ^ 2 ≤ ⟪w, ML (Lam M * M.R) w⟫ := by
  obtain ⟨c0, hc0, hc⟩ := exists_pos_lower (fun i => (av M i)⁻¹) (fun i => inv_pos.mpr (av_pos M i))
  refine ⟨c0 / 2, by positivity, fun w => ?_⟩
  set a := av M
  set u := uv M
  set ω : Fin d → ℝ := fun i => w i / a i with hω
  have hwω : ∀ j, w j = ω j * a j := by
    intro j; simp only [hω]; rw [div_mul_cancel₀ _ (av_pos M j).ne']
  set m : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => u i * M.R i j * a j with hm
  have hsum : ⟪w, ML (Lam M * M.R) w⟫ = ∑ i, ∑ j, m i j * ω i * ω j := by
    rw [inner_ML_sum]
    simp only [Lam, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hwω i, hwω j]; simp only [hm, Matrix.of_apply]
    field_simp [(av_pos M i).ne']
    ring
  have hrow : ∀ i, ∑ j, m i j = u i := by
    intro i
    have := congrFun (R_av M) i
    simp only [Matrix.mulVec, dotProduct] at this
    simp only [hm, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ j, M.R i j * a j) = 1 from this, mul_one]
  have hcol : ∀ i, ∑ j, m j i = a i := by
    intro i
    have := congrFun (RT_uv M) i
    simp only [Matrix.mulVec, dotProduct, transpose_apply] at this
    simp only [hm, Matrix.of_apply, ← Finset.sum_mul]
    rw [show ∑ j, u j * M.R j i = ∑ j, M.R j i * u j from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, this, one_mul]
  have hoff : ∀ i j, i ≠ j → m i j ≤ 0 := by
    intro i j hij
    simp only [hm, Matrix.of_apply]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (uv_pos M i).le (R_offdiag M hij)) (av_pos M j).le
  rw [hsum, zmat_identity]
  have hL := zmat_last_nonneg m hoff ω
  have hF : ∑ i, c0 * w i ^ 2 ≤ ∑ i, ((∑ j, m i j) + ∑ j, m j i) * ω i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hrow, hcol, hwω i]
    have hai := av_pos M i
    have hui := uv_pos M i
    have h1 : c0 * (ω i * a i) ^ 2 ≤ a i * ω i ^ 2 := by
      have := hc i
      have h2 : c0 * a i ≤ 1 := by
        calc c0 * a i ≤ (a i)⁻¹ * a i := mul_le_mul_of_nonneg_right this hai.le
          _ = 1 := inv_mul_cancel₀ hai.ne'
      have : c0 * (ω i * a i) ^ 2 = (c0 * a i) * (a i * ω i ^ 2) := by ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) h2
    nlinarith [sq_nonneg (ω i)]
  have hn : ‖w‖ ^ 2 = ∑ i, w i ^ 2 := EuclideanSpace.real_norm_sq_eq w
  rw [hn]
  rw [← Finset.mul_sum] at hF
  linarith

/-- Finsler-type absorption -/
lemma finsler (a γ K K' : ℝ) (ha : 0 < a) (hγ : 0 < γ) (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    ∃ t0 > 0, ∀ t ≥ t0, ∀ α β F T : ℝ, 0 ≤ α → 0 ≤ β → (0 < α ∨ 0 < β) →
      a * α ^ 2 - K * α * β - K' * β ^ 2 ≤ F → γ * β ^ 2 ≤ T → 0 < F + t * T := by
  set t0 := (K' + K ^ 2 / (2 * a) + a) / γ with ht0
  have ht0pos : 0 < t0 := by positivity
  refine ⟨t0, ht0pos, fun t ht α β F T hα hβ hαβ hF hT => ?_⟩
  have key : a * α ^ 2 / 2 + K ^ 2 * β ^ 2 / (2 * a) - K * α * β = (a * α - K * β) ^ 2 / (2 * a) := by
    field_simp; ring
  have hkey : 0 ≤ (a * α - K * β) ^ 2 / (2 * a) := by positivity
  have htT : t * (γ * β ^ 2) ≤ t * T := mul_le_mul_of_nonneg_left hT (by linarith)
  have ht2 : t0 * (γ * β ^ 2) ≤ t * (γ * β ^ 2) :=
    mul_le_mul_of_nonneg_right ht (by positivity)
  have ht3 : t0 * (γ * β ^ 2) = K' * β ^ 2 + K ^ 2 * β ^ 2 / (2 * a) + a * β ^ 2 := by
    rw [ht0]; field_simp
  have hfin : 0 < a * α ^ 2 / 2 + a * β ^ 2 := by
    rcases hαβ with h | h
    · have : 0 < α ^ 2 := by positivity
      have : 0 ≤ β ^ 2 := sq_nonneg _
      nlinarith
    · have : 0 < β ^ 2 := by positivity
      have : 0 ≤ α ^ 2 := sq_nonneg _
      nlinarith
  linarith

end CQ


open GPhNGIDiffusion.EMError Matrix
open scoped RealInnerProductSpace

namespace CQ

variable {d : ℕ} (M : Model d)

noncomputable def eB : Fin d → ℝ := fun i => if xv M i = 0 then 1 else 0
noncomputable def cc : Fin d → ℝ := fun i => M.p i * (xv M i)⁻¹
noncomputable def LB : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => eB M i * (uv M i / av M i)
noncomputable def Q0 : Matrix (Fin d) (Fin d) ℝ :=
  Xi M + vecMulVec (cc M) (eB M) + vecMulVec (eB M) (cc M)
noncomputable def Qt (t : ℝ) : Matrix (Fin d) (Fin d) ℝ := Q0 M + t • LB M

noncomputable def eBv : E d := WithLp.toLp 2 (eB M)
noncomputable def cv : E d := WithLp.toLp 2 (cc M)
noncomputable def oneV (d : ℕ) : E d := WithLp.toLp 2 (fun _ => 1)
noncomputable def pV : E d := WithLp.toLp 2 M.p
noncomputable def xV : E d := WithLp.toLp 2 (xv M)
noncomputable def zB (z : E d) : E d := ML (diagonal (eB M)) z
noncomputable def zA (z : E d) : E d := z - zB M z

lemma herm_of (A : Matrix (Fin d) (Fin d) ℝ) (h : Aᵀ = A) : A.IsHermitian := by
  unfold IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]; exact h

lemma vmv_T (a b : Fin d → ℝ) : (vecMulVec a b)ᵀ = vecMulVec b a := by
  ext i j; simp [vecMulVec_apply, mul_comm]

lemma Qt_symm (t : ℝ) : (Qt M t)ᵀ = Qt M t := by
  simp only [Qt, Q0, LB, Xi, transpose_add, transpose_smul, diagonal_transpose, vmv_T]
  abel

lemma Xi_symm : (Xi M)ᵀ = Xi M := by simp [Xi]

lemma eB_cases (i : Fin d) : (xv M i = 0 ∧ eB M i = 1) ∨ (xv M i ≠ 0 ∧ eB M i = 0) := by
  by_cases h : xv M i = 0 <;> simp [eB, h]

lemma zB_coord (z : E d) (i : Fin d) : zB M z i = eB M i * z i := ML_diag_coord _ _ _

lemma zA_coord (z : E d) (i : Fin d) : zA M z i = z i - eB M i * z i := by
  simp [zA, zB_coord]

lemma zA_add_zB (z : E d) : zA M z + zB M z = z := by simp [zA]

lemma zA_zero (z : E d) (i : Fin d) (hi : xv M i = 0) : zA M z i = 0 := by
  rw [zA_coord]; simp [eB, hi]

lemma ML_vmv (a b : Fin d → ℝ) (z : E d) :
    ML (vecMulVec a b) z = ⟪WithLp.toLp 2 b, z⟫ • WithLp.toLp 2 a := by
  ext i
  simp only [ML_coord, vecMulVec_apply, PiLp.smul_apply, inner_eq_sum, smul_eq_mul,
    PiLp.toLp_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Xi_zA (z : E d) : ML (Xi M) z = ML (Xi M) (zA M z) := by
  ext i
  simp only [Xi, ML_diag_coord, zA_coord]
  rcases eB_cases M i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1]
  · simp [h2]

lemma cv_zA (z : E d) : ⟪cv M, z⟫ = ⟪cv M, zA M z⟫ := by
  simp only [inner_eq_sum, cv, PiLp.toLp_apply, zA_coord, cc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eB_cases M i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1]
  · simp [h2]

lemma eBv_zB (z : E d) : ⟪eBv M, z⟫ = ⟪eBv M, zB M z⟫ := by
  simp only [inner_eq_sum, eBv, PiLp.toLp_apply, zB_coord]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eB_cases M i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h2]
  · simp [h2]

lemma R_zA (z : E d) (i : Fin d) (hi : xv M i = 0) : ML M.R (zA M z) i = 0 := by
  rw [ML_coord]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : xv M j = 0
  · simp [zA_zero M z j hj]
  · simp [R_BA M hi hj]

lemma R_split (z : E d) : ML M.R z = ML M.R (zA M z) + ML M.R (zB M z) := by
  rw [← map_add, zA_add_zB]

lemma eBv_R (z : E d) : ⟪eBv M, ML M.R z⟫ = ⟪eBv M, ML M.R (zB M z)⟫ := by
  rw [R_split M z, inner_add_right]
  have : ⟪eBv M, ML M.R (zA M z)⟫ = 0 := by
    simp only [inner_eq_sum, eBv, PiLp.toLp_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eB_cases M i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [R_zA M z i h1]
    · simp [h2]
  rw [this, zero_add]

lemma LB_R (z : E d) :
    ⟪ML (LB M) z, ML M.R z⟫ = ⟪zB M z, ML (Lam M * M.R) (zB M z)⟫ := by
  rw [ML_mul]
  simp only [inner_eq_sum, LB, Lam, ML_diag_coord, zB_coord]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eB_cases M i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : ML M.R z i = ML M.R (zB M z) i := by
      rw [R_split M z, PiLp.add_apply, R_zA M z i h1, zero_add]
    rw [this, h2]; ring
  · simp [h2]

lemma quad_LB : ∃ l0 > 0, ∀ z : E d, l0 * ‖zB M z‖ ^ 2 ≤ ⟪z, ML (LB M) z⟫ := by
  obtain ⟨l0, hl0, hl⟩ := exists_pos_lower (fun i => uv M i / av M i)
    (fun i => div_pos (uv_pos M i) (av_pos M i))
  refine ⟨l0, hl0, fun z => ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq, inner_ML_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [LB, diagonal_apply_ne _ (Ne.symm hj)])
    (by simp)]
  simp only [LB, diagonal_apply_eq, zB_coord]
  rcases eB_cases M i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    have := hl i
    nlinarith [sq_nonneg (z i)]
  · simp [h2]

lemma quad_Xi : ∃ X0 > 0, ∀ z : E d, X0 * ‖zA M z‖ ^ 2 ≤ ⟪z, ML (Xi M) z⟫ := by
  obtain ⟨X, hX, hXb⟩ := exists_upper (xv M)
  refine ⟨X⁻¹, inv_pos.mpr hX, fun z => ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq, inner_ML_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Xi, diagonal_apply_ne _ (Ne.symm hj)])
    (by simp)]
  simp only [Xi, diagonal_apply_eq, zA_coord]
  rcases eB_cases M i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · rw [h2]
    have hxpos : 0 < xv M i := lt_of_le_of_ne (xv_nonneg M i) (Ne.symm h1)
    have : X⁻¹ ≤ (xv M i)⁻¹ := inv_anti₀ hxpos (hXb i)
    nlinarith [sq_nonneg (z i)]

lemma Qt_xV (t : ℝ) : ML (Qt M t) (xV M) = oneV d := by
  have hcx : ⟪cv M, xV M⟫ = 1 := by
    simp only [inner_eq_sum, cv, xV, PiLp.toLp_apply, cc]
    rw [← M.hp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : xv M i = 0
    · simp [h, p_B M h]
    · field_simp
  have hex : ⟪eBv M, xV M⟫ = 0 := by
    simp only [inner_eq_sum, eBv, xV, PiLp.toLp_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eB_cases M i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1]
    · simp [h2]
  simp only [Qt, Q0, ML_add, ML_smul, ML_vmv]
  rw [show WithLp.toLp 2 (eB M) = eBv M from rfl, show WithLp.toLp 2 (cc M) = cv M from rfl,
    hex, hcx]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, ML_diag_coord, Xi, LB, smul_eq_mul, zero_mul,
    one_mul, eBv, xV, oneV, PiLp.toLp_apply, zero_smul]
  rcases eB_cases M i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h2, h1]

end CQ


open GPhNGIDiffusion.EMError Matrix
open scoped RealInnerProductSpace

namespace CQ

variable {d : ℕ} (M : Model d)

lemma norm_split (z : E d) : ‖z‖ ≤ ‖zA M z‖ + ‖zB M z‖ := by
  conv_lhs => rw [← zA_add_zB M z]
  exact norm_add_le _ _

lemma nonzero_split (z : E d) (hz : z ≠ 0) : 0 < ‖zA M z‖ ∨ 0 < ‖zB M z‖ := by
  by_contra h
  push Not at h
  apply hz
  have h1 : zA M z = 0 := norm_le_zero_iff.mp h.1
  have h2 : zB M z = 0 := norm_le_zero_iff.mp h.2
  rw [← zA_add_zB M z, h1, h2, add_zero]

lemma abs_mul_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : -(A * B) ≤ x * y := by
  have : |x * y| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  linarith [neg_abs_le (x * y)]

lemma symm_inner (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ = A) (u w : E d) :
    ⟪u, ML A w⟫ = ⟪ML A u, w⟫ := by
  have := inner_ML_transpose A u w; rwa [hA] at this

lemma quadQ (t : ℝ) (z : E d) : ⟪z, ML (Qt M t) z⟫ =
    (⟪z, ML (Xi M) z⟫ + 2 * (⟪cv M, z⟫ * ⟪eBv M, z⟫)) + t * ⟪z, ML (LB M) z⟫ := by
  simp only [Qt, Q0, ML_add, ML_smul, ML_vmv, inner_add_right, real_inner_smul_right]
  rw [show WithLp.toLp 2 (eB M) = eBv M from rfl, show WithLp.toLp 2 (cc M) = cv M from rfl]
  rw [real_inner_comm (cv M) z, real_inner_comm (eBv M) z]; ring

lemma quadS (t : ℝ) (z : E d) :
    ⟪z, ML (Qt M t * M.R + M.Rᵀ * Qt M t) z⟫ = 2 * ⟪ML (Qt M t) z, ML M.R z⟫ := by
  rw [ML_add, inner_add_right, ML_mul, ML_mul, symm_inner _ (Qt_symm M t), inner_ML_transpose,
    real_inner_comm (ML M.R z)]
  ring

lemma QR_expand (t : ℝ) (z : E d) : ⟪ML (Qt M t) z, ML M.R z⟫ =
    (⟪zA M z, ML (Xi M * M.R) (zA M z)⟫ + ⟪zA M z, ML (Xi M * M.R) (zB M z)⟫
      + ⟪eBv M, zB M z⟫ * ⟪cv M, ML M.R z⟫ + ⟪cv M, zA M z⟫ * ⟪eBv M, ML M.R (zB M z)⟫)
      + t * ⟪zB M z, ML (Lam M * M.R) (zB M z)⟫ := by
  have hXi : ⟪ML (Xi M) z, ML M.R z⟫ = ⟪zA M z, ML (Xi M * M.R) (zA M z)⟫
      + ⟪zA M z, ML (Xi M * M.R) (zB M z)⟫ := by
    rw [Xi_zA, ← symm_inner _ (Xi_symm M), ← ML_mul,
      show ML (Xi M * M.R) z = ML (Xi M * M.R) (zA M z) + ML (Xi M * M.R) (zB M z) by
        rw [← map_add, zA_add_zB], inner_add_right]
  simp only [Qt, Q0, ML_add, ML_smul, ML_vmv, inner_add_left, real_inner_smul_left]
  rw [show WithLp.toLp 2 (eB M) = eBv M from rfl, show WithLp.toLp 2 (cc M) = cv M from rfl]
  rw [hXi, LB_R, eBv_zB M z, cv_zA M z, eBv_R M z]

lemma Q_lower (X0 : ℝ) (hXi : ∀ z : E d, X0 * ‖zA M z‖ ^ 2 ≤ ⟪z, ML (Xi M) z⟫) (z : E d) :
    X0 * ‖zA M z‖ ^ 2 - (2 * (‖cv M‖ * ‖eBv M‖)) * ‖zA M z‖ * ‖zB M z‖ - 0 * ‖zB M z‖ ^ 2
      ≤ ⟪z, ML (Xi M) z⟫ + 2 * (⟪cv M, z⟫ * ⟪eBv M, z⟫) := by
  have h1 := hXi z
  have hc : |⟪cv M, z⟫| ≤ ‖cv M‖ * ‖zA M z‖ := by
    rw [cv_zA]; exact abs_real_inner_le_norm _ _
  have he : |⟪eBv M, z⟫| ≤ ‖eBv M‖ * ‖zB M z‖ := by
    rw [eBv_zB]; exact abs_real_inner_le_norm _ _
  have hp := abs_mul_bound hc he
  have : ‖cv M‖ * ‖zA M z‖ * (‖eBv M‖ * ‖zB M z‖)
      = ‖cv M‖ * ‖eBv M‖ * ‖zA M z‖ * ‖zB M z‖ := by ring
  nlinarith

lemma S_lower (a0 : ℝ)
    (hcore : ∀ w : E d, (∀ i, xv M i = 0 → w i = 0) → a0 * ‖w‖ ^ 2 ≤ ⟪w, ML (Xi M * M.R) w⟫)
    (z : E d) :
    a0 * ‖zA M z‖ ^ 2
      - (‖ML (Xi M * M.R)‖ + 2 * (‖cv M‖ * ‖eBv M‖) * ‖ML M.R‖) * ‖zA M z‖ * ‖zB M z‖
      - (‖cv M‖ * ‖eBv M‖) * ‖ML M.R‖ * ‖zB M z‖ ^ 2
      ≤ ⟪zA M z, ML (Xi M * M.R) (zA M z)⟫ + ⟪zA M z, ML (Xi M * M.R) (zB M z)⟫
        + ⟪eBv M, zB M z⟫ * ⟪cv M, ML M.R z⟫ + ⟪cv M, zA M z⟫ * ⟪eBv M, ML M.R (zB M z)⟫ := by
  set α := ‖zA M z‖
  set β := ‖zB M z‖
  have h1 := hcore (zA M z) (zA_zero M z)
  have h2 : -(‖ML (Xi M * M.R)‖ * (α * β)) ≤ ⟪zA M z, ML (Xi M * M.R) (zB M z)⟫ := by
    have := inner_ML_le (Xi M * M.R) (zA M z) (zB M z)
    linarith [neg_abs_le ⟪zA M z, ML (Xi M * M.R) (zB M z)⟫]
  have hRz : ‖ML M.R z‖ ≤ ‖ML M.R‖ * (α + β) :=
    ((ML M.R).le_opNorm z).trans (mul_le_mul_of_nonneg_left (norm_split M z) (norm_nonneg _))
  have h3 : -((‖eBv M‖ * β) * (‖cv M‖ * (‖ML M.R‖ * (α + β))))
      ≤ ⟪eBv M, zB M z⟫ * ⟪cv M, ML M.R z⟫ := by
    apply abs_mul_bound (abs_real_inner_le_norm _ _)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hRz (norm_nonneg _))
  have hRB : ‖ML M.R (zB M z)‖ ≤ ‖ML M.R‖ * β := (ML M.R).le_opNorm _
  have h4 : -((‖cv M‖ * α) * (‖eBv M‖ * (‖ML M.R‖ * β)))
      ≤ ⟪cv M, zA M z⟫ * ⟪eBv M, ML M.R (zB M z)⟫ := by
    apply abs_mul_bound (abs_real_inner_le_norm _ _)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hRB (norm_nonneg _))
  have e3 : (‖eBv M‖ * β) * (‖cv M‖ * (‖ML M.R‖ * (α + β)))
      = (‖cv M‖ * ‖eBv M‖) * ‖ML M.R‖ * α * β + (‖cv M‖ * ‖eBv M‖) * ‖ML M.R‖ * β ^ 2 := by ring
  have e4 : (‖cv M‖ * α) * (‖eBv M‖ * (‖ML M.R‖ * β))
      = (‖cv M‖ * ‖eBv M‖) * ‖ML M.R‖ * α * β := by ring
  have e2 : ‖ML (Xi M * M.R)‖ * (α * β) = ‖ML (Xi M * M.R)‖ * α * β := by ring
  have e0 : (‖ML (Xi M * M.R)‖ + 2 * (‖cv M‖ * ‖eBv M‖) * ‖ML M.R‖) * α * β
      = ‖ML (Xi M * M.R)‖ * α * β + 2 * ((‖cv M‖ * ‖eBv M‖) * ‖ML M.R‖ * α * β) := by ring
  rw [e3] at h3; rw [e4] at h4; rw [e2] at h2; rw [e0]
  linarith

lemma ML_Pm (w : E d) :
    ML (1 - Matrix.of (fun i (_ : Fin d) => M.p i)) w = w - ⟪oneV d, w⟫ • pV M := by
  ext i
  rw [ML_coord]
  simp only [Matrix.sub_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum, oneV, pV, PiLp.toLp_apply]
  rw [sub_right_inj]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => mul_comm (M.p i) (w j)

lemma Pm_T : (1 - Matrix.of (fun i (_ : Fin d) => M.p i))ᵀ
    = 1 - Matrix.of (fun (_ : Fin d) j => M.p j) := by
  ext i j; simp [transpose_apply, Matrix.one_apply, eq_comm]

lemma R_xV : ML M.R (xV M) = pV M := by
  simp [ML_apply, xV, R_xv, pV]

lemma S2_nonneg (t : ℝ) (hS : ∀ z : E d, 0 ≤ ⟪z, ML (Qt M t * M.R + M.Rᵀ * Qt M t) z⟫)
    (z : E d) :
    0 ≤ ⟪z, ML (Qt M t * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Qt M t) z⟫ := by
  set Q := Qt M t
  have hsum : ⟪z, ML (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q) z⟫
      = 2 * ⟪ML Q z, ML (1 - Matrix.of (fun i (_ : Fin d) => M.p i)) (ML M.R z)⟫ := by
    rw [ML_add, inner_add_right, ML_mul, ML_mul, ML_mul, ML_mul, symm_inner _ (Qt_symm M t),
      inner_ML_transpose, ← Pm_T, inner_ML_transpose, real_inner_comm (ML Q z)]
    ring
  rw [hsum]
  set s := ⟪oneV d, ML M.R z⟫
  set w0 := z - s • xV M
  have hRw : ML M.R w0 = ML (1 - Matrix.of (fun i (_ : Fin d) => M.p i)) (ML M.R z) := by
    rw [ML_Pm, map_sub, map_smul, R_xV]
  have hQw : ML Q w0 = ML Q z - s • oneV d := by
    rw [map_sub, map_smul, Qt_xV]
  have hop : ⟪oneV d, pV M⟫ = 1 := by
    simp only [inner_eq_sum, oneV, pV, PiLp.toLp_apply, one_mul]; exact M.hp_sum
  have hkey : ⟪ML Q w0, ML M.R w0⟫
      = ⟪ML Q z, ML (1 - Matrix.of (fun i (_ : Fin d) => M.p i)) (ML M.R z)⟫ := by
    rw [hQw, hRw, ML_Pm, inner_sub_left, real_inner_smul_left]
    have : ⟪oneV d, ML M.R z - s • pV M⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, hop]; ring
    rw [this]; ring
  have := hS w0
  rw [quadS] at this
  rw [← hkey]; linarith

theorem cqlf_exists : ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosDef ∧ (Q * M.R + M.Rᵀ * Q).PosDef ∧
      (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef := by
  obtain ⟨X0, hX0, hXi⟩ := quad_Xi M
  obtain ⟨l0, hl0, hLB⟩ := quad_LB M
  obtain ⟨a0, ha0, hcore⟩ := core_coercive M
  obtain ⟨γ, hγ, hlam⟩ := lam_coercive M
  obtain ⟨t1, -, hQ⟩ := finsler X0 l0 (2 * (‖cv M‖ * ‖eBv M‖)) 0 hX0 hl0 (by positivity) le_rfl
  obtain ⟨t2, -, hS⟩ := finsler a0 γ
    (‖ML (Xi M * M.R)‖ + 2 * (‖cv M‖ * ‖eBv M‖) * ‖ML M.R‖) ((‖cv M‖ * ‖eBv M‖) * ‖ML M.R‖)
    ha0 hγ (by positivity) (by positivity)
  set t := max t1 t2
  have hQpos : ∀ z : E d, z ≠ 0 → 0 < ⟪z, ML (Qt M t) z⟫ := by
    intro z hz
    rw [quadQ]
    exact hQ t (le_max_left _ _) _ _ _ _ (norm_nonneg _) (norm_nonneg _) (nonzero_split M z hz)
      (Q_lower M X0 hXi z) (hLB z)
  have hSpos : ∀ z : E d, z ≠ 0 → 0 < ⟪z, ML (Qt M t * M.R + M.Rᵀ * Qt M t) z⟫ := by
    intro z hz
    rw [quadS, QR_expand]
    have := hS t (le_max_right _ _) _ _ _ _ (norm_nonneg _) (norm_nonneg _) (nonzero_split M z hz)
      (S_lower M a0 hcore z) (hlam (zB M z))
    linarith
  have hSnn : ∀ z : E d, 0 ≤ ⟪z, ML (Qt M t * M.R + M.Rᵀ * Qt M t) z⟫ := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    · exact (hSpos z hz).le
  have hne : ∀ v : Fin d → ℝ, v ≠ 0 → WithLp.toLp 2 v ≠ (0 : E d) := by
    intro v hv h0; apply hv
    have := congrArg WithLp.ofLp h0; simpa using this
  have hSsymm : (Qt M t * M.R + M.Rᵀ * Qt M t)ᵀ = Qt M t * M.R + M.Rᵀ * Qt M t := by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, Qt_symm, add_comm]
  refine ⟨Qt M t, ?_, ?_, ?_⟩
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨herm_of _ (Qt_symm M t), fun v hv => ?_⟩
    have h := quad_eq_inner (Qt M t) (WithLp.toLp 2 v)
    rw [h]; exact hQpos _ (hne v hv)
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨herm_of _ hSsymm, fun v hv => ?_⟩
    have h := quad_eq_inner (Qt M t * M.R + M.Rᵀ * Qt M t) (WithLp.toLp 2 v)
    rw [h]; exact hSpos _ (hne v hv)
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨herm_of _ ?_, fun v => ?_⟩
    · rw [transpose_add, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
        transpose_transpose, Qt_symm, Pm_T, ← Pm_T M, transpose_transpose, add_comm,
        Matrix.mul_assoc]
    · have h := quad_eq_inner (Qt M t * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Qt M t) (WithLp.toLp 2 v)
      rw [h]; exact S2_nonneg M t hSnn _

end CQ


open GPhNGIDiffusion.EMError Matrix

theorem solution {d : ℕ} (M : Model d) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosDef ∧ (Q * M.R + M.Rᵀ * Q).PosDef ∧
      (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef :=
  CQ.cqlf_exists M

