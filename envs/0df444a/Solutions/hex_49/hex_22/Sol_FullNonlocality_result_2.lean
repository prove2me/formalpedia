-- Prove2me | solution 1 for FullNonlocality.result_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:00:36.868716+00:00
-- url     : https://prove2.me/submissions/ea546191-f07d-44e3-ad53-c9a53c8c311f

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt
import Theorems.hex_4c.hex_5b.Thm_FullNonlocality_theorem_2

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix FullNonlocality
open scoped ComplexOrder Kronecker

namespace Anti3

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### A spectral pseudo-inverse -/

noncomputable def UU (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Matrix ι ι ℂ :=
  (hS.eigenvectorUnitary : Matrix ι ι ℂ)

noncomputable def DD (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Matrix ι ι ℂ :=
  diagonal (fun i => ((hS.eigenvalues i : ℝ) : ℂ))

noncomputable def DDi (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Matrix ι ι ℂ :=
  diagonal (fun i => (((hS.eigenvalues i)⁻¹ : ℝ) : ℂ))

noncomputable def Sp (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Matrix ι ι ℂ :=
  UU S hS * DDi S hS * star (UU S hS)

lemma S_eq (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : S = UU S hS * DD S hS * star (UU S hS) := by
  conv_lhs => rw [hS.spectral_theorem]
  rfl

lemma UU_star_mul (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : star (UU S hS) * UU S hS = 1 :=
  Unitary.coe_star_mul_self _

lemma conj_mul (U D E : Matrix ι ι ℂ) (hU : star U * U = 1) :
    U * D * star U * (U * E * star U) = U * (D * E) * star U := by
  calc U * D * star U * (U * E * star U) = U * D * (star U * U) * E * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (D * E) * star U := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma DD_DDi_DD (S : Matrix ι ι ℂ) (hS : S.IsHermitian) :
    DD S hS * DDi S hS * DD S hS = DD S hS := by
  simp only [DD, DDi, diagonal_mul_diagonal]
  congr 1; funext i
  by_cases h : hS.eigenvalues i = 0
  · simp [h]
  · push_cast; field_simp

lemma S_Sp_S (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : S * Sp S hS * S = S := by
  have hU := UU_star_mul S hS
  have hSe := S_eq S hS
  have hSp : Sp S hS = UU S hS * DDi S hS * star (UU S hS) := rfl
  rw [hSp]
  calc S * (UU S hS * DDi S hS * star (UU S hS)) * S
      = (UU S hS * DD S hS * star (UU S hS)) * (UU S hS * DDi S hS * star (UU S hS)) *
          (UU S hS * DD S hS * star (UU S hS)) := by rw [← hSe]
    _ = UU S hS * (DD S hS * DDi S hS * DD S hS) * star (UU S hS) := by
        rw [conj_mul _ _ _ hU, conj_mul _ _ _ hU]
    _ = S := by rw [DD_DDi_DD, ← hSe]

lemma Sp_S_comm (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Sp S hS * S = S * Sp S hS := by
  have hU := UU_star_mul S hS
  have hSe := S_eq S hS
  have hSp : Sp S hS = UU S hS * DDi S hS * star (UU S hS) := rfl
  rw [hSp]
  calc UU S hS * DDi S hS * star (UU S hS) * S
      = (UU S hS * DDi S hS * star (UU S hS)) * (UU S hS * DD S hS * star (UU S hS)) := by
        rw [← hSe]
    _ = UU S hS * (DDi S hS * DD S hS) * star (UU S hS) := conj_mul _ _ _ hU
    _ = UU S hS * (DD S hS * DDi S hS) * star (UU S hS) := by
        congr 2; simp only [DD, DDi, diagonal_mul_diagonal]; congr 1; funext i; ring
    _ = (UU S hS * DD S hS * star (UU S hS)) * (UU S hS * DDi S hS * star (UU S hS)) :=
        (conj_mul _ _ _ hU).symm
    _ = S * (UU S hS * DDi S hS * star (UU S hS)) := by rw [← hSe]

lemma Sp_herm (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : (Sp S hS)ᴴ = Sp S hS := by
  unfold Sp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  simp [DDi, Matrix.diagonal_conjTranspose]

/-- The orthogonal projection onto the range of `S`. -/
noncomputable def QQ (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Matrix ι ι ℂ := S * Sp S hS

lemma QQ_idem (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : QQ S hS * QQ S hS = QQ S hS := by
  unfold QQ
  rw [← Matrix.mul_assoc, S_Sp_S]

lemma QQ_herm (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : (QQ S hS)ᴴ = QQ S hS := by
  unfold QQ
  rw [Matrix.conjTranspose_mul, Sp_herm, hS, Sp_S_comm]

lemma one_sub_QQ_S (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : (1 - QQ S hS) * S = 0 := by
  unfold QQ
  rw [Matrix.sub_mul, Matrix.one_mul, S_Sp_S, sub_self]

lemma one_sub_QQ_psd (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : (1 - QQ S hS).PosSemidef := by
  have h : 1 - QQ S hS = (1 - QQ S hS)ᴴ * (1 - QQ S hS) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, QQ_herm, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, QQ_idem]
    abel
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _


/-! ### Vector identities -/

lemma star_dot_swap (u v : ι → ℂ) : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

lemma trace_mul_pure (M : Matrix ι ι ℂ) (a : ι → ℂ) :
    (M * vecMulVec a (star a)).trace = star a ⬝ᵥ (M *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

lemma dot_self_re_nonneg (w : ι → ℂ) : 0 ≤ (star w ⬝ᵥ w).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun b _ => by
    rw [show star (w b) * w b = ((Complex.normSq (w b) : ℝ) : ℂ) by
      rw [Complex.normSq_eq_conj_mul_self]; rfl]
    simp [Complex.normSq_nonneg]

lemma dot_self_im (w : ι → ℂ) : (star w ⬝ᵥ w).im = 0 := by
  simp only [dotProduct, Pi.star_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun b _ => by
    rw [show star (w b) * w b = ((Complex.normSq (w b) : ℝ) : ℂ) by
      rw [Complex.normSq_eq_conj_mul_self]; rfl]
    simp

/-! ### The three-state construction -/

/-- Gram matrix. -/
def Gm (φ : Fin 3 → ι → ℂ) (a b : Fin 3) : ℂ := star (φ a) ⬝ᵥ φ b

/-- The frame operator `Σ_j |φ_j⟩⟨φ_j|`. -/
def Sfr (φ : Fin 3 → ι → ℂ) : Matrix ι ι ℂ := ∑ j, vecMulVec (φ j) (star (φ j))

lemma Sfr_psd (φ : Fin 3 → ι → ℂ) : (Sfr φ).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ => Matrix.posSemidef_vecMulVec_self_star (φ j)

/-- The quadratic form `q_i(x)` on `ℂ³`. -/
noncomputable def q3 (G : Fin 3 → Fin 3 → ℂ) (i : Fin 3) (x : Fin 3 → ℂ) : ℂ :=
  G (i + 1) (i + 1) / 2 * (star (x (i + 1)) * x (i + 1)) +
    G (i + 2) (i + 2) / 2 * (star (x (i + 2)) * x (i + 2)) +
    G (i + 1) (i + 2) * (star (x (i + 1)) * x (i + 2)) +
    G (i + 2) (i + 1) * (star (x (i + 2)) * x (i + 1))

/-- The operator `T_i`. -/
noncomputable def Tm (φ : Fin 3 → ι → ℂ) (i : Fin 3) : Matrix ι ι ℂ :=
  (Gm φ (i + 1) (i + 1) / 2) • vecMulVec (φ (i + 1)) (star (φ (i + 1))) +
    (Gm φ (i + 2) (i + 2) / 2) • vecMulVec (φ (i + 2)) (star (φ (i + 2))) +
    Gm φ (i + 1) (i + 2) • vecMulVec (φ (i + 1)) (star (φ (i + 2))) +
    Gm φ (i + 2) (i + 1) • vecMulVec (φ (i + 2)) (star (φ (i + 1)))

lemma vmv_mulVec_dot (a b v : ι → ℂ) :
    star v ⬝ᵥ (vecMulVec a (star b) *ᵥ v) = star (star a ⬝ᵥ v) * (star b ⬝ᵥ v) := by
  rw [star_dot_swap]
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Finset.mul_sum,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

lemma Tm_quad (φ : Fin 3 → ι → ℂ) (i : Fin 3) (v : ι → ℂ) :
    star v ⬝ᵥ (Tm φ i *ᵥ v) = q3 (Gm φ) i (fun a => star (φ a) ⬝ᵥ v) := by
  simp only [Tm, q3, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, vmv_mulVec_dot]

lemma Gm_conj (φ : Fin 3 → ι → ℂ) (a b : Fin 3) : star (Gm φ a b) = Gm φ b a := star_dot_swap _ _

lemma Gm_diag_real (φ : Fin 3 → ι → ℂ) (a : Fin 3) : ((Gm φ a a).re : ℂ) = Gm φ a a := by
  apply Complex.ext <;> simp [Gm, dot_self_im]

lemma q3_nonneg (G : Fin 3 → Fin 3 → ℂ) (i : Fin 3) (x : Fin 3 → ℂ)
    (hconj : star (G (i + 1) (i + 2)) = G (i + 2) (i + 1))
    (hA : ((G (i + 1) (i + 1)).re : ℂ) = G (i + 1) (i + 1)) (hA0 : 0 ≤ (G (i + 1) (i + 1)).re)
    (hB : ((G (i + 2) (i + 2)).re : ℂ) = G (i + 2) (i + 2)) (hB0 : 0 ≤ (G (i + 2) (i + 2)).re)
    (hc : ‖G (i + 1) (i + 2)‖ ^ 2 ≤ 1 / 4 * (G (i + 1) (i + 1)).re * (G (i + 2) (i + 2)).re) :
    0 ≤ (q3 G i x).re ∧ (q3 G i x).im = 0 := by
  set A := (G (i + 1) (i + 1)).re
  set B := (G (i + 2) (i + 2)).re
  set c := G (i + 1) (i + 2)
  set xj := x (i + 1)
  set xk := x (i + 2)
  have e : q3 G i x = ((A / 2 * Complex.normSq xj + B / 2 * Complex.normSq xk +
      2 * (c * (star xj * xk)).re : ℝ) : ℂ) := by
    unfold q3
    rw [← hA, ← hB, ← hconj]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.div_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      norm_num
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.div_im, Complex.div_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      norm_num
      ring
  rw [e, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hz : |(c * (star xj * xk)).re| ≤ ‖c‖ * (‖xj‖ * ‖xk‖) := by
    calc |(c * (star xj * xk)).re| ≤ ‖c * (star xj * xk)‖ := Complex.abs_re_le_norm _
      _ = ‖c‖ * (‖xj‖ * ‖xk‖) := by rw [norm_mul, norm_mul, norm_star]
  have hnj : Complex.normSq xj = ‖xj‖ ^ 2 := Complex.normSq_eq_norm_sq xj
  have hnk : Complex.normSq xk = ‖xk‖ ^ 2 := Complex.normSq_eq_norm_sq xk
  rw [hnj, hnk]
  have h1 : (2 * ‖c‖ * (‖xj‖ * ‖xk‖)) ^ 2 ≤ (A / 2 * ‖xj‖ ^ 2 + B / 2 * ‖xk‖ ^ 2) ^ 2 := by
    have h2 : 0 ≤ (A * ‖xj‖ ^ 2 - B * ‖xk‖ ^ 2) ^ 2 := sq_nonneg _
    have h3 : (2 * ‖c‖ * (‖xj‖ * ‖xk‖)) ^ 2 = 4 * ‖c‖ ^ 2 * (‖xj‖ ^ 2 * ‖xk‖ ^ 2) := by ring
    rw [h3]
    have h4 : 4 * ‖c‖ ^ 2 * (‖xj‖ ^ 2 * ‖xk‖ ^ 2) ≤ A * B * (‖xj‖ ^ 2 * ‖xk‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    nlinarith
  have h5 : 2 * ‖c‖ * (‖xj‖ * ‖xk‖) ≤ A / 2 * ‖xj‖ ^ 2 + B / 2 * ‖xk‖ ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
  have h6 := neg_abs_le (c * (star xj * xk)).re
  linarith


lemma Tm_herm (φ : Fin 3 → ι → ℂ) (i : Fin 3) : (Tm φ i).IsHermitian := by
  ext a b
  have h1 := Gm_conj φ (i + 1) (i + 1)
  have h2 := Gm_conj φ (i + 2) (i + 2)
  have h3 := Gm_conj φ (i + 1) (i + 2)
  have h4 := Gm_conj φ (i + 2) (i + 1)
  simp only [Matrix.conjTranspose_apply, Tm, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, Pi.star_apply, star_add, star_mul', star_star]
  rw [show star (Gm φ (i + 1) (i + 1) / 2) = Gm φ (i + 1) (i + 1) / 2 by
      rw [star_div₀, h1]; norm_num,
    show star (Gm φ (i + 2) (i + 2) / 2) = Gm φ (i + 2) (i + 2) / 2 by
      rw [star_div₀, h2]; norm_num, h3, h4]
  ring

lemma ne12 (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide

lemma Tm_psd (φ : Fin 3 → ι → ℂ)
    (h : ∀ a b, a ≠ b → ‖Gm φ a b‖ ^ 2 ≤ 1 / 4 * (Gm φ a a).re * (Gm φ b b).re) (i : Fin 3) :
    (Tm φ i).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Tm_herm φ i) fun v => ?_
  rw [Tm_quad]
  obtain ⟨h1, h2⟩ := q3_nonneg (Gm φ) i (fun a => star (φ a) ⬝ᵥ v) (Gm_conj φ _ _)
    (Gm_diag_real φ _) (dot_self_re_nonneg _) (Gm_diag_real φ _) (dot_self_re_nonneg _)
    (h _ _ (ne12 i))
  exact Complex.nonneg_iff.mpr ⟨h1, h2.symm⟩

lemma f01 : (0 : Fin 3) + 1 = 1 := by decide
lemma f02 : (0 : Fin 3) + 2 = 2 := by decide
lemma f11 : (1 : Fin 3) + 1 = 2 := by decide
lemma f12 : (1 : Fin 3) + 2 = 0 := by decide
lemma f21 : (2 : Fin 3) + 1 = 0 := by decide
lemma f22 : (2 : Fin 3) + 2 = 1 := by decide

lemma sum_q3 (G : Fin 3 → Fin 3 → ℂ) (x : Fin 3 → ℂ) :
    ∑ i, q3 G i x = ∑ a, ∑ b, G a b * (star (x a) * x b) := by
  simp only [q3, Fin.sum_univ_three, f01, f02, f11, f12, f21, f22]
  ring

lemma star_sum_dot (φ : Fin 3 → ι → ℂ) (x : Fin 3 → ℂ) (w : ι → ℂ) :
    star (∑ a, x a • φ a) ⬝ᵥ w = ∑ a, star (x a) * (star (φ a) ⬝ᵥ w) := by
  rw [star_sum, sum_dotProduct]
  simp only [star_smul, smul_dotProduct, smul_eq_mul]

lemma dot_sum_smul (φ : Fin 3 → ι → ℂ) (x : Fin 3 → ℂ) (v : ι → ℂ) :
    v ⬝ᵥ (∑ b, x b • φ b) = ∑ b, x b * (v ⬝ᵥ φ b) := by
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

lemma gram_form (φ : Fin 3 → ι → ℂ) (x : Fin 3 → ℂ) :
    ∑ a, ∑ b, Gm φ a b * (star (x a) * x b) =
      star (∑ a, x a • φ a) ⬝ᵥ (∑ b, x b • φ b) := by
  rw [star_sum_dot]
  simp only [dot_sum_smul, Finset.mul_sum, Gm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma sum_Tm (φ : Fin 3 → ι → ℂ) : ∑ i, Tm φ i = Sfr φ * Sfr φ := by
  have e : Sfr φ * Sfr φ = ∑ a, ∑ b, Gm φ a b • vecMulVec (φ a) (star (φ b)) := by
    simp only [Sfr, Finset.sum_mul_sum, vecMulVec_mul_vecMulVec]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ext x y
    simp [vecMulVec_apply, Gm]
    ring
  rw [e]
  ext x y
  simp only [Tm, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, f01, f02, f11, f12, f21, f22]
  ring

lemma one_sub_QQ_sq (S : Matrix ι ι ℂ) (hS : S.IsHermitian) :
    (1 - QQ S hS)ᴴ * (1 - QQ S hS) = 1 - QQ S hS := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, QQ_herm, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, QQ_idem]
  abel

lemma QQ_fix (φ : Fin 3 → ι → ℂ) (hS : (Sfr φ).IsHermitian) (j : Fin 3) :
    QQ (Sfr φ) hS *ᵥ φ j = φ j := by
  set Q := QQ (Sfr φ) hS
  have hterm : ∀ a, star (φ a) ⬝ᵥ ((1 - Q) *ᵥ φ a) =
      star ((1 - Q) *ᵥ φ a) ⬝ᵥ ((1 - Q) *ᵥ φ a) := by
    intro a
    rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, one_sub_QQ_sq]
  have hsum : ∑ a, star (φ a) ⬝ᵥ ((1 - Q) *ᵥ φ a) = 0 := by
    have : ((1 - Q) * Sfr φ).trace = 0 := by rw [one_sub_QQ_S, Matrix.trace_zero]
    rw [← this, Sfr, Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun a _ => (trace_mul_pure _ _).symm
  simp only [hterm] at hsum
  have hre : ∀ a, (star ((1 - Q) *ᵥ φ a) ⬝ᵥ ((1 - Q) *ᵥ φ a)).re = 0 := by
    intro a
    have h0 := congrArg Complex.re hsum
    rw [Complex.re_sum, Complex.zero_re] at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => dot_self_re_nonneg _).mp h0 a
      (Finset.mem_univ a)
  have hz : star ((1 - Q) *ᵥ φ j) ⬝ᵥ ((1 - Q) *ᵥ φ j) = 0 :=
    Complex.ext (hre j) (dot_self_im _)
  have hw := dotProduct_star_self_eq_zero.mp hz
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
  exact hw.symm

lemma frame_mulVec (φ : Fin 3 → ι → ℂ) (w : ι → ℂ) :
    Sfr φ *ᵥ w = ∑ a, (star (φ a) ⬝ᵥ w) • φ a := by
  simp only [Sfr, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, vecMulVec_apply,
    Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => by ring

lemma hSf (φ : Fin 3 → ι → ℂ) : (Sfr φ).IsHermitian := (Sfr_psd φ).isHermitian

/-- The antidistinguishing measurement. -/
noncomputable def Mfam (φ : Fin 3 → ι → ℂ) (i : Fin 3) : Matrix ι ι ℂ :=
  Sp (Sfr φ) (hSf φ) * Tm φ i * Sp (Sfr φ) (hSf φ) +
    (if i = 0 then 1 - QQ (Sfr φ) (hSf φ) else 0)

lemma Mfam_psd (φ : Fin 3 → ι → ℂ)
    (h : ∀ a b, a ≠ b → ‖Gm φ a b‖ ^ 2 ≤ 1 / 4 * (Gm φ a a).re * (Gm φ b b).re) (i : Fin 3) :
    (Mfam φ i).PosSemidef := by
  have hPh : (Sp (Sfr φ) (hSf φ))ᴴ = Sp (Sfr φ) (hSf φ) := Sp_herm _ _
  have h1 : (Sp (Sfr φ) (hSf φ) * Tm φ i * Sp (Sfr φ) (hSf φ)).PosSemidef := by
    have := (Tm_psd φ h i).conjTranspose_mul_mul_same (Sp (Sfr φ) (hSf φ))
    rwa [hPh] at this
  unfold Mfam
  split_ifs
  · exact h1.add (one_sub_QQ_psd _ _)
  · rw [add_zero]; exact h1

lemma Mfam_sum (φ : Fin 3 → ι → ℂ) : ∑ i, Mfam φ i = 1 := by
  have hsT : ∑ i, Sp (Sfr φ) (hSf φ) * Tm φ i * Sp (Sfr φ) (hSf φ) =
      Sp (Sfr φ) (hSf φ) * (Sfr φ * Sfr φ) * Sp (Sfr φ) (hSf φ) := by
    rw [← sum_Tm, Matrix.mul_sum, Matrix.sum_mul]
  have hQ : Sp (Sfr φ) (hSf φ) * (Sfr φ * Sfr φ) * Sp (Sfr φ) (hSf φ) = QQ (Sfr φ) (hSf φ) := by
    have h1 : Sp (Sfr φ) (hSf φ) * (Sfr φ * Sfr φ) * Sp (Sfr φ) (hSf φ) =
        (Sp (Sfr φ) (hSf φ) * Sfr φ) * (Sfr φ * Sp (Sfr φ) (hSf φ)) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Sp_S_comm]
    exact QQ_idem _ _
  have hif : ∑ i : Fin 3, (if i = 0 then 1 - QQ (Sfr φ) (hSf φ) else 0) =
      1 - QQ (Sfr φ) (hSf φ) := by
    rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 3), if_pos (Finset.mem_univ _)]
  unfold Mfam
  rw [Finset.sum_add_distrib, hsT, hQ, hif]
  abel

lemma Mfam_trace (φ : Fin 3 → ι → ℂ)
    (h : ∀ a b, a ≠ b → ‖Gm φ a b‖ ^ 2 ≤ 1 / 4 * (Gm φ a a).re * (Gm φ b b).re) (i : Fin 3) :
    (Mfam φ i * vecMulVec (φ i) (star (φ i))).trace = 0 := by
  have hPh : (Sp (Sfr φ) (hSf φ))ᴴ = Sp (Sfr φ) (hSf φ) := Sp_herm _ _
  unfold Mfam
  rw [Matrix.add_mul, Matrix.trace_add, trace_mul_pure, trace_mul_pure]
  have hB : star (φ i) ⬝ᵥ ((if i = 0 then 1 - QQ (Sfr φ) (hSf φ) else 0) *ᵥ φ i) = 0 := by
    split_ifs
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, QQ_fix φ (hSf φ) i, sub_self, dotProduct_zero]
    · rw [Matrix.zero_mulVec, dotProduct_zero]
  rw [hB, add_zero]
  have e1 : star (φ i) ⬝ᵥ ((Sp (Sfr φ) (hSf φ) * Tm φ i * Sp (Sfr φ) (hSf φ)) *ᵥ φ i) =
      star (Sp (Sfr φ) (hSf φ) *ᵥ φ i) ⬝ᵥ (Tm φ i *ᵥ (Sp (Sfr φ) (hSf φ) *ᵥ φ i)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, star_mulVec, hPh]
  rw [e1, Tm_quad]
  -- the kernel argument
  have hy : ∀ a, star (φ a) ⬝ᵥ (Sp (Sfr φ) (hSf φ) *ᵥ φ i) =
      star (φ a) ⬝ᵥ (Sp (Sfr φ) (hSf φ) *ᵥ φ i) := fun a => rfl
  let y : Fin 3 → ℂ := fun a => star (φ a) ⬝ᵥ (Sp (Sfr φ) (hSf φ) *ᵥ φ i)
  let u : Fin 3 → ℂ := fun a => (if a = i then 1 else 0) - y a
  have hu : ∑ a, u a • φ a = 0 := by
    have h1 : ∑ a, y a • φ a = Sfr φ *ᵥ (Sp (Sfr φ) (hSf φ) *ᵥ φ i) :=
      (frame_mulVec φ _).symm
    have h2 : Sfr φ *ᵥ (Sp (Sfr φ) (hSf φ) *ᵥ φ i) = φ i := by
      rw [Matrix.mulVec_mulVec]
      exact QQ_fix φ (hSf φ) i
    have h3 : ∑ a, u a • φ a = ∑ a, (if a = i then (1 : ℂ) else 0) • φ a - ∑ a, y a • φ a := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => sub_smul _ _ _
    rw [h3, h1, h2]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      sub_self]
  have hzero : ∀ i', q3 (Gm φ) i' u = 0 := by
    have htot : ∑ i', q3 (Gm φ) i' u = 0 := by
      rw [sum_q3, gram_form, hu, dotProduct_zero]
    have hnn : ∀ i', 0 ≤ (q3 (Gm φ) i' u).re ∧ (q3 (Gm φ) i' u).im = 0 := fun i' =>
      q3_nonneg (Gm φ) i' u (Gm_conj φ _ _) (Gm_diag_real φ _) (dot_self_re_nonneg _)
        (Gm_diag_real φ _) (dot_self_re_nonneg _) (h _ _ (ne12 i'))
    intro i'
    have hre := congrArg Complex.re htot
    rw [Complex.re_sum, Complex.zero_re] at hre
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => (hnn b).1).mp hre i' (Finset.mem_univ _)
    exact Complex.ext this (hnn i').2
  have hj : y (i + 1) = - u (i + 1) := by
    simp only [u, show i + 1 ≠ i by fin_cases i <;> decide, if_false]; ring
  have hk : y (i + 2) = - u (i + 2) := by
    simp only [u, show i + 2 ≠ i by fin_cases i <;> decide, if_false]; ring
  have := hzero i
  show q3 (Gm φ) i y = 0
  unfold q3 at this ⊢
  rw [hj, hk]
  simp only [star_neg, neg_mul_neg]
  exact this

/-- **Three states with pairwise overlaps at most `1/2` (relative to their norms) are
antidistinguishable.** -/
theorem anti3 (φ : Fin 3 → ι → ℂ)
    (h : ∀ a b, a ≠ b → ‖Gm φ a b‖ ^ 2 ≤ 1 / 4 * (Gm φ a a).re * (Gm φ b b).re) :
    FullNonlocality.IsAntidistinguishable (fun i => vecMulVec (φ i) (star (φ i))) :=
  ⟨Mfam φ, ⟨Mfam_psd φ h, Mfam_sum φ⟩, Mfam_trace φ h⟩

end Anti3

namespace QAux

/-- Bob's (unnormalized) post-measurement vector for Alice's rank-one element `|E⟩⟨E|`. -/
noncomputable def postVec {ιA ιB : Type} [Fintype ιA] (ψ : ιA × ιB → ℂ) (E : ιA → ℂ) : ιB → ℂ :=
  fun b => ∑ a, star (E a) * ψ (a, b)

lemma condOp_pure {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) (E : ιA → ℂ) :
    condOp (pureState ψ) (vecMulVec E (star E)) =
      vecMulVec (postVec ψ E) (star (postVec ψ E)) := by
  ext b b'
  simp only [condOp, pureState, Matrix.mul_apply, Matrix.kroneckerMap_apply, vecMulVec_apply,
    Matrix.one_apply, Fintype.sum_prod_type, postVec, Pi.star_apply, star_sum, star_mul',
    star_star, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring


end QAux

namespace Chirp

/-- `ζ = e^{iπ/d}`, a primitive `2d`-th root of unity. -/
noncomputable def zeta (d : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / d)

lemma zeta_ne_zero (d : ℕ) : zeta d ≠ 0 := Complex.exp_ne_zero _

lemma zeta_pow_two_d (d : ℕ) (hd : d ≠ 0) : zeta d ^ (2 * d) = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have : ((2 * d : ℕ) : ℂ) * (Real.pi * Complex.I / d) = 2 * Real.pi * Complex.I := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    push_cast; field_simp
  rw [this, Complex.exp_two_pi_mul_I]

lemma zeta_zpow_two_d (d : ℕ) (hd : d ≠ 0) (k : ℤ) : zeta d ^ (2 * (d : ℤ) * k) = 1 := by
  rw [_root_.zpow_mul, show (2 * (d : ℤ)) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    zeta_pow_two_d d hd, _root_.one_zpow]

lemma zeta_periodic (d : ℕ) (hd : d ≠ 0) (n k : ℤ) :
    zeta d ^ (n + 2 * (d : ℤ) * k) = zeta d ^ n := by
  rw [zpow_add₀ (zeta_ne_zero d), zeta_zpow_two_d d hd, mul_one]

lemma norm_zeta (d : ℕ) : ‖zeta d‖ = 1 := by
  unfold zeta
  rw [Complex.norm_exp]
  simp

lemma star_zeta (d : ℕ) : star (zeta d) = (zeta d)⁻¹ := by
  unfold zeta
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofReal, map_div₀]
  ring

lemma star_zeta_zpow (d : ℕ) (n : ℤ) : star (zeta d ^ n) = zeta d ^ (-n) := by
  rw [star_zpow₀, star_zeta, _root_.inv_zpow']


lemma zeta_zpow_eq_exp (d : ℕ) (n : ℤ) :
    zeta d ^ n = Complex.exp (n * (Real.pi * Complex.I / d)) := by
  unfold zeta; rw [Complex.exp_int_mul]

lemma zeta_two_mul_eq_one_iff (d : ℕ) (hd : 0 < d) (a : ℤ) :
    zeta d ^ (2 * a) = 1 ↔ (d : ℤ) ∣ a := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [zeta_zpow_eq_exp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h4 : (2 * (a : ℂ)) * (Real.pi * Complex.I) = (n * (2 * Real.pi * Complex.I)) * d := by
      have := hn
      push_cast at this
      rw [mul_div_assoc', div_eq_iff hd'] at this
      exact this
    have h2 : (2 * Real.pi * Complex.I : ℂ) * ((a : ℂ) - n * d) = 0 := by
      linear_combination h4
    have h3 : (a : ℂ) = n * d := by
      rcases mul_eq_zero.mp h2 with h | h
      · exfalso; simp [hpi, hI] at h
      · linear_combination h
    refine ⟨n, ?_⟩
    have : ((a : ℤ) : ℂ) = ((d * n : ℤ) : ℂ) := by push_cast; rw [h3]; ring
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp

lemma geom (d : ℕ) (hd : 0 < d) (a : ℤ) :
    ∑ j : Fin d, zeta d ^ (2 * a * (j : ℤ)) = if (d : ℤ) ∣ a then (d : ℂ) else 0 := by
  have e : ∀ j : Fin d, zeta d ^ (2 * a * (j : ℤ)) = (zeta d ^ (2 * a)) ^ (j : ℕ) := by
    intro j; rw [_root_.zpow_mul, zpow_natCast]
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => (zeta d ^ (2 * a)) ^ j)]
  split_ifs with h
  · rw [(zeta_two_mul_eq_one_iff d hd a).mpr h]
    simp
  · have hne : zeta d ^ (2 * a) ≠ 1 := fun h' => h ((zeta_two_mul_eq_one_iff d hd a).mp h')
    rw [geom_sum_eq hne]
    have hpow : (zeta d ^ (2 * a)) ^ d = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, show 2 * a * (d : ℤ) = 2 * (d : ℤ) * a by ring,
        zeta_zpow_two_d d hd.ne' a]
    rw [hpow, sub_self, zero_div]


/-- The chirp phase `φ_m(x) = x(x+d) + 2mx`. -/
def phi (d : ℕ) (m : ℤ) (x : ℤ) : ℤ := x * (x + d) + 2 * m * x

lemma phi_periodic (d : ℕ) (hd : d ≠ 0) (m x t : ℤ) :
    zeta d ^ phi d m (x + d * t) = zeta d ^ phi d m x := by
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self t
  have : phi d m (x + d * t) = phi d m x + 2 * (d : ℤ) * (x * t + m * t + d * r) := by
    unfold phi
    have : (d : ℤ) * (d : ℤ) * (t * (t + 1)) = 2 * d * (d * r) := by rw [hr]; ring
    linear_combination this
  rw [this, zeta_periodic d hd]

lemma fin_add_val (d : ℕ) (j a : Fin d) :
    (((j + a : Fin d) : ℕ) : ℤ) = (j : ℤ) + (a : ℤ) + d * (-(((j : ℕ) + (a : ℕ)) / d : ℕ)) := by
  rw [Fin.val_add]
  have h := Nat.mod_add_div ((j : ℕ) + (a : ℕ)) d
  have h2 : ((((j : ℕ) + (a : ℕ)) % d : ℕ) : ℤ) =
      ((j : ℕ) + (a : ℕ) : ℤ) - d * ((((j : ℕ) + (a : ℕ)) / d : ℕ) : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    simp only [Nat.cast_add, Nat.cast_mul] at this
    linarith
  rw [h2]
  push_cast
  ring

lemma chirp_sq (d : ℕ) (hd : 0 < d) (m : ℤ) :
    (∑ j : Fin d, zeta d ^ phi d m j) * star (∑ j : Fin d, zeta d ^ phi d m j) = d := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [star_sum, Finset.sum_mul_sum]
  simp only [star_zeta_zpow]
  rw [Finset.sum_comm]
  have hshift : ∀ j' : Fin d, ∑ j : Fin d, zeta d ^ phi d m j * zeta d ^ (-phi d m j') =
      ∑ a : Fin d, zeta d ^ ((a : ℤ) * a + a * d + 2 * m * a) * zeta d ^ (2 * (a : ℤ) * j') := by
    intro j'
    rw [← Fintype.sum_equiv (Equiv.addLeft j')
      (fun a => zeta d ^ phi d m (((j' + a : Fin d) : ℕ) : ℤ) * zeta d ^ (-phi d m j')) _
      (fun a => rfl)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [fin_add_val, phi_periodic d hd.ne', ← zpow_add₀ (zeta_ne_zero d),
      ← zpow_add₀ (zeta_ne_zero d)]
    congr 1
    unfold phi
    ring
  simp only [hshift]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, geom d hd]
  rw [Finset.sum_eq_single (0 : Fin d)]
  · simp
  · intro a _ ha
    rw [if_neg, mul_zero]
    intro hdiv
    apply ha
    have h1 : (a : ℕ) < d := a.isLt
    have h2 : (d : ℤ) ∣ (a : ℤ) := hdiv
    have h3 : (a : ℕ) = 0 := by
      have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity) (by exact_mod_cast h1) h2
      exact_mod_cast this
    exact Fin.ext h3
  · simp

end Chirp

namespace MaxEnt

open Chirp

/-- Three orthonormal bases of `ℂ^d`: standard (`x = 0`), Fourier (`x = 1`) and chirp (`x = 2`). -/
noncomputable def bv (d : ℕ) (x : Fin 3) (k : Fin d) (j : Fin d) : ℂ :=
  if x = 0 then (if j = k then 1 else 0)
  else if x = 1 then ((Real.sqrt d)⁻¹ : ℝ) * zeta d ^ (2 * (k : ℤ) * (j : ℤ))
  else ((Real.sqrt d)⁻¹ : ℝ) * zeta d ^ phi d k j

lemma inv_sqrt_sq (d : ℕ) (hd : 0 < d) :
    (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = 1 / (d : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  push_cast; ring

lemma star_inv_sqrt (d : ℕ) : star ((((Real.sqrt d)⁻¹ : ℝ)) : ℂ) = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) :=
  Complex.conj_ofReal _

lemma dvd_sub_iff_eq (d : ℕ) (j j' : Fin d) : (d : ℤ) ∣ ((j : ℤ) - (j' : ℤ)) ↔ j = j' := by
  constructor
  · intro h
    have h1 := j.isLt
    have h2 := j'.isLt
    obtain ⟨c, hc⟩ := h
    have : c = 0 := by
      by_contra hc0
      rcases lt_or_gt_of_ne hc0 with h3 | h3
      · have : (d : ℤ) * c ≤ -d := by nlinarith
        omega
      · have : (d : ℤ) * c ≥ d := by nlinarith
        omega
    subst this
    exact Fin.ext (by omega)
  · rintro rfl; simp

lemma bv_complete (d : ℕ) (hd : 0 < d) (x : Fin 3) (j j' : Fin d) :
    ∑ k, bv d x k j * star (bv d x k j') = if j = j' then 1 else 0 := by
  have h := inv_sqrt_sq d hd
  have hs := star_inv_sqrt d
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hx0 : x = 0
  · subst hx0
    simp only [bv, if_true]
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [if_neg (Ne.symm hk), zero_mul]) (by simp)]
    rw [if_pos rfl, one_mul]
    by_cases hj : j = j'
    · subst hj; simp
    · rw [if_neg (Ne.symm hj), if_neg hj, star_zero]
  · by_cases hx1 : x = 1
    · subst hx1
      simp only [bv, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, star_mul', hs,
        star_zeta_zpow]
      have e : ∀ k : Fin d, (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (2 * (k : ℤ) * (j : ℤ)) *
          ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (-(2 * (k : ℤ) * (j' : ℤ)))) =
          1 / (d : ℂ) * zeta d ^ (2 * ((j : ℤ) - (j' : ℤ)) * (k : ℤ)) := by
        intro k
        rw [← h, mul_mul_mul_comm, ← zpow_add₀ (zeta_ne_zero d)]
        congr 2; ring
      simp only [e, ← Finset.mul_sum, geom d hd, dvd_sub_iff_eq]
      split_ifs <;> first | (field_simp; done) | simp
    · have hx2 : x = 2 := by fin_cases x <;> simp_all
      subst hx2
      simp only [bv, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false,
        star_mul', hs, star_zeta_zpow]
      have e : ∀ k : Fin d, (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ phi d k j *
          ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (-phi d k j')) =
          1 / (d : ℂ) * zeta d ^ ((j : ℤ) * (j + d) - (j' : ℤ) * (j' + d)) *
            zeta d ^ (2 * ((j : ℤ) - (j' : ℤ)) * (k : ℤ)) := by
        intro k
        rw [mul_mul_mul_comm, ← zpow_add₀ (zeta_ne_zero d), h, mul_assoc,
          ← zpow_add₀ (zeta_ne_zero d)]
        congr 2; unfold phi; ring
      simp only [e, ← Finset.mul_sum, geom d hd, dvd_sub_iff_eq]
      split_ifs with hj
      · subst hj; simp; field_simp
      · simp

lemma bv_norm (d : ℕ) (hd : 0 < d) (x : Fin 3) (k : Fin d) :
    ∑ j, bv d x k j * star (bv d x k j) = 1 := by
  have h := inv_sqrt_sq d hd
  have hs := star_inv_sqrt d
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hz : ∀ n : ℤ, zeta d ^ n * zeta d ^ (-n) = 1 := fun n => by
    rw [← zpow_add₀ (zeta_ne_zero d), add_neg_cancel, zpow_zero]
  by_cases hx0 : x = 0
  · subst hx0
    simp [bv, Finset.sum_ite_eq']
  · by_cases hx1 : x = 1
    · subst hx1
      simp only [bv, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, star_mul', hs,
        star_zeta_zpow]
      have e : ∀ j : Fin d, (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (2 * (k : ℤ) * (j : ℤ)) *
          ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (-(2 * (k : ℤ) * (j : ℤ)))) = 1 / (d : ℂ) := by
        intro j; rw [mul_mul_mul_comm, h, hz, mul_one]
      simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · have hx2 : x = 2 := by fin_cases x <;> simp_all
      subst hx2
      simp only [bv, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false,
        star_mul', hs, star_zeta_zpow]
      have e : ∀ j : Fin d, (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ phi d k j *
          ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (-phi d k j)) = 1 / (d : ℂ) := by
        intro j; rw [mul_mul_mul_comm, h, hz, mul_one]
      simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp


lemma norm_zeta_zpow (d : ℕ) (n : ℤ) : ‖zeta d ^ n‖ = 1 := by
  rw [norm_zpow, norm_zeta, _root_.one_zpow]

lemma norm_sq_bv (d : ℕ) (hd : 0 < d) (x : Fin 3) (hx : x ≠ 0) (k j : Fin d) :
    ‖bv d x k j‖ ^ 2 = 1 / (d : ℝ) := by
  have hs : ‖(((Real.sqrt d)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / (d : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  unfold bv
  rw [if_neg hx]
  split_ifs <;> rw [norm_mul, mul_pow, hs, norm_zeta_zpow, one_pow, mul_one]

lemma bv_cross_01_eq (d : ℕ) (hd : 0 < d) (x' : Fin 3) (hx' : x' ≠ 0) (k k' : Fin d) :
    ‖∑ a, bv d 0 k a * star (bv d x' k' a)‖ ^ 2 = 1 / (d : ℝ) := by
  have e : ∑ a, bv d 0 k a * star (bv d x' k' a) = star (bv d x' k' k) := by
    simp only [bv, if_true]
    rw [Finset.sum_eq_single k (fun a _ ha => by rw [if_neg ha, zero_mul]) (by simp), if_pos rfl,
      one_mul]
  rw [e, norm_star, norm_sq_bv d hd x' hx']

lemma bv_cross_10_eq (d : ℕ) (hd : 0 < d) (x : Fin 3) (hx : x ≠ 0) (k k' : Fin d) :
    ‖∑ a, bv d x k a * star (bv d 0 k' a)‖ ^ 2 = 1 / (d : ℝ) := by
  have e : ∑ a, bv d x k a * star (bv d 0 k' a) = bv d x k k' := by
    simp only [bv, if_true]
    rw [Finset.sum_eq_single k' (fun a _ ha => by rw [if_neg ha, star_zero, mul_zero]) (by simp),
      if_pos rfl, star_one, mul_one]
  rw [e, norm_sq_bv d hd x hx]

lemma bv_cross_12_eq (d : ℕ) (hd0 : 0 < d) (k k' : Fin d) :
    ‖∑ a, bv d 1 k a * star (bv d 2 k' a)‖ ^ 2 = 1 / (d : ℝ) := by
  have h := inv_sqrt_sq d hd0
  have hs := star_inv_sqrt d
  have e : ∑ a, bv d 1 k a * star (bv d 2 k' a) =
      1 / (d : ℂ) * star (∑ a : Fin d, zeta d ^ phi d ((k' : ℤ) - k) a) := by
    simp only [bv, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, if_false, if_true, star_mul', hs, star_zeta_zpow, star_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_mul_mul_comm, h, ← zpow_add₀ (zeta_ne_zero d)]
    congr 2
    unfold phi; ring
  rw [e, norm_mul, mul_pow, norm_star]
  have hS : ‖∑ a : Fin d, zeta d ^ phi d ((k' : ℤ) - k) a‖ ^ 2 = d := by
    have := chirp_sq d hd0 ((k' : ℤ) - k)
    have h1 : (Complex.normSq (∑ a : Fin d, zeta d ^ phi d ((k' : ℤ) - k) a) : ℂ) = d := by
      rw [← Complex.mul_conj]; exact this
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast h1
  rw [hS]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  rw [norm_div, norm_one, Complex.norm_natCast]
  field_simp

lemma bv_cross_eq (d : ℕ) (hd : 0 < d) (x x' : Fin 3) (hx : x ≠ x') (k k' : Fin d) :
    ‖∑ a, bv d x k a * star (bv d x' k' a)‖ ^ 2 = 1 / (d : ℝ) := by
  fin_cases x <;> fin_cases x' <;> simp at hx
  · exact bv_cross_01_eq d hd 1 (by decide) k k'
  · exact bv_cross_01_eq d hd 2 (by decide) k k'
  · exact bv_cross_10_eq d hd 1 (by decide) k k'
  · exact bv_cross_12_eq d hd k k'
  · exact bv_cross_10_eq d hd 2 (by decide) k k'
  · have e : ∑ a, bv d 2 k a * star (bv d 1 k' a) =
        star (∑ a, bv d 1 k' a * star (bv d 2 k a)) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [star_mul', star_star, mul_comm]
    rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl]
    rw [e, norm_star]
    exact bv_cross_12_eq d hd k' k

end MaxEnt

namespace R2

open MaxEnt QAux

/-! ### Tensor powers -/

/-- Alice's product vectors on `k` copies. -/
def EEg {O ι : Type} (k : ℕ) (e : O → ι → ℂ) (s : Fin k → O) : (Fin k → ι) → ℂ :=
  fun i => ∏ t, e (s t) (i t)

lemma EEg_complete {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι] [DecidableEq ι] (k : ℕ)
    (e : O → ι → ℂ) (he : ∀ j j', ∑ a, e a j * star (e a j') = if j = j' then 1 else 0) :
    ∑ s : Fin k → O, vecMulVec (EEg k e s) (star (EEg k e s)) = 1 := by
  ext i i'
  simp only [Matrix.sum_apply, vecMulVec_apply, EEg, Pi.star_apply, star_prod,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t b => e b (i t) * star (e b (i' t)))]
  simp only [he, Finset.prod_boole, Matrix.one_apply]
  congr 1
  simp only [Finset.mem_univ, true_implies]
  exact propext ⟨fun h => funext h, fun h t => by rw [h]⟩

lemma postVec_EEg {O ιA ιB : Type} [Fintype ιA] (ψ : ιA × ιB → ℂ) (k : ℕ) (e : O → ιA → ℂ)
    (s : Fin k → O) :
    postVec (tensorPowBipartite ψ k) (EEg k e s) = fun j => ∏ t, postVec ψ (e (s t)) (j t) := by
  funext j
  simp only [postVec, tensorPowBipartite, EEg, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t a => star (e (s t) a) * ψ (a, j t))]

lemma dot_prod_g {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (f g : Fin k → ι → ℂ) :
    star (fun j : Fin k → ι => ∏ t, f t (j t)) ⬝ᵥ (fun j => ∏ t, g t (j t)) =
      ∏ t, (star (f t) ⬝ᵥ g t) := by
  simp only [dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t c => star (f t c) * g t c)]

lemma tensor_density {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) (hψ : IsUnitVec ψ) (k : ℕ) :
    IsDensityMatrix (pureState (tensorPowBipartite ψ k)) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  have h1 : ∑ p : ιA × ιB, ψ p * star (ψ p) = 1 := by
    have : ∀ p : ιA × ιB, ψ p * star (ψ p) = ((‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
      intro p
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [this]
    rw [← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  simp only [pureState, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, tensorPowBipartite, star_prod, ← Finset.prod_mul_distrib]
  have h2 : ∀ i : Fin k → ιA, ∑ j : Fin k → ιB,
      ∏ t, ψ (i t, j t) * star (ψ (i t, j t)) = ∏ t, ∑ c, ψ (i t, c) * star (ψ (i t, c)) := fun i =>
    (Fintype.prod_sum (fun t c => ψ (i t, c) * star (ψ (i t, c)))).symm
  simp only [h2]
  rw [← Fintype.prod_sum (fun t a => ∑ c, ψ (a, c) * star (ψ (a, c)))]
  rw [Fintype.sum_prod_type] at h1
  exact Finset.prod_eq_one fun t _ => h1


/-! ### Alice's reduced state and its eigenbasis -/

section Eigen

variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- `ρ_A = Ψ Ψ*`, with `Ψ_{ab} = ψ(a,b)`. -/
def rhoA (ψ : ιA × ιB → ℂ) : Matrix ιA ιA ℂ := fun a a' => ∑ b, ψ (a, b) * star (ψ (a', b))

lemma rhoA_eq (ψ : ιA × ιB → ℂ) :
    rhoA ψ = (Matrix.of fun a b => ψ (a, b)) * (Matrix.of fun a b => ψ (a, b))ᴴ := by
  ext a a'
  simp [rhoA, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma rhoA_psd (ψ : ιA × ιB → ℂ) : (rhoA ψ).PosSemidef := by
  rw [rhoA_eq]; exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Bob's Gram entries are `⟨e'|ρ_A|e⟩`. -/
lemma gram1 (ψ : ιA × ιB → ℂ) (e e' : ιA → ℂ) :
    star (postVec ψ e) ⬝ᵥ postVec ψ e' = star e' ⬝ᵥ (rhoA ψ *ᵥ e) := by
  simp only [postVec, rhoA, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
    star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

noncomputable def UA (ψ : ιA × ιB → ℂ) : Matrix ιA ιA ℂ :=
  ((rhoA_psd ψ).1.eigenvectorUnitary : Matrix ιA ιA ℂ)

noncomputable def lamA (ψ : ιA × ιB → ℂ) : ιA → ℝ := (rhoA_psd ψ).1.eigenvalues

lemma lamA_nonneg (ψ : ιA × ιB → ℂ) (i : ιA) : 0 ≤ lamA ψ i :=
  (rhoA_psd ψ).eigenvalues_nonneg i

lemma UA_star_mul (ψ : ιA × ιB → ℂ) : star (UA ψ) * UA ψ = 1 := Unitary.coe_star_mul_self _

lemma UA_mul_star (ψ : ιA × ιB → ℂ) : UA ψ * star (UA ψ) = 1 := Unitary.coe_mul_star_self _

lemma rhoA_spec (ψ : ιA × ιB → ℂ) :
    rhoA ψ = UA ψ * diagonal (fun i => ((lamA ψ i : ℝ) : ℂ)) * star (UA ψ) := by
  conv_lhs => rw [(rhoA_psd ψ).1.spectral_theorem]
  rfl

lemma rhoA_mul_UA (ψ : ιA × ιB → ℂ) :
    rhoA ψ * UA ψ = UA ψ * diagonal (fun i => ((lamA ψ i : ℝ) : ℂ)) := by
  conv_lhs => rw [rhoA_spec]
  rw [Matrix.mul_assoc, UA_star_mul, Matrix.mul_one]

/-- The eigenvector equation `ρ u_i = λ_i u_i` for the columns of `U`. -/
lemma rhoA_col (ψ : ιA × ιB → ℂ) (i : ιA) :
    rhoA ψ *ᵥ (fun j => UA ψ j i) = ((lamA ψ i : ℝ) : ℂ) • (fun j => UA ψ j i) := by
  funext j
  have := congrFun (congrFun (rhoA_mul_UA ψ) j) i
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [this, mul_comm]

/-- The support of `ρ_A`. -/
abbrev Supp (ψ : ιA × ιB → ℂ) := {i : ιA // lamA ψ i ≠ 0}

/-- An entangled vector has Schmidt rank at least two. -/
lemma two_le_card_supp (ψ : ιA × ιB → ℂ) (hent : ¬ IsProduct ψ) : 2 ≤ Fintype.card (Supp ψ) := by
  by_contra hlt
  push Not at hlt
  apply hent
  -- coefficients `c_i(b) = Σ_a conj(U a i) ψ(a,b)`
  set c : ιA → ιB → ℂ := fun i b => ∑ a, star (UA ψ a i) * ψ (a, b) with hc
  have hexp : ∀ a b, ψ (a, b) = ∑ i, UA ψ a i * c i b := by
    intro a b
    have h1 := congrFun (congrFun (UA_mul_star ψ) a)
    simp only [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ a', ∑ i, UA ψ a i * (star (UA ψ a' i) * ψ (a', b)) =
        (if a = a' then 1 else 0) * ψ (a', b) := by
      intro a'
      have h2 := h1 a'
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h2
      rw [← h2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hzero : ∀ i, lamA ψ i = 0 → ∀ b, c i b = 0 := by
    intro i hi
    set Ψ : Matrix ιA ιB ℂ := Matrix.of fun a b => ψ (a, b) with hΨ
    have hcM : ∀ b, c i b = (star (UA ψ) * Ψ) i b := by
      intro b; simp [hc, hΨ, Matrix.mul_apply, Matrix.star_apply]
    have hD : star (UA ψ) * rhoA ψ * UA ψ = diagonal (fun i => ((lamA ψ i : ℝ) : ℂ)) := by
      rw [Matrix.mul_assoc, rhoA_mul_UA, ← Matrix.mul_assoc, UA_star_mul, Matrix.one_mul]
    have hsum : ∑ b, c i b * star (c i b) = ((lamA ψ i : ℝ) : ℂ) := by
      have h1 : ∑ b, c i b * star (c i b) =
          ((star (UA ψ) * Ψ) * (star (UA ψ) * Ψ)ᴴ) i i := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hcM]
      rw [h1, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      have h2 : star (UA ψ) * Ψ * (Ψᴴ * UA ψ) = star (UA ψ) * rhoA ψ * UA ψ := by
        rw [rhoA_eq, ← hΨ, Matrix.star_eq_conjTranspose]; simp only [Matrix.mul_assoc]
      rw [Matrix.star_eq_conjTranspose] at h2
      rw [← Matrix.star_eq_conjTranspose] at h2 ⊢
      rw [h2, hD, Matrix.diagonal_apply_eq]
    rw [hi, Complex.ofReal_zero] at hsum
    have h3 : star (c i) ⬝ᵥ c i = 0 := by
      rw [← hsum]; simp only [dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have h4 := dotProduct_star_self_eq_zero.mp h3
    intro b; exact congrFun h4 b
  by_cases hex : ∃ i0, lamA ψ i0 ≠ 0
  · obtain ⟨i0, hi0⟩ := hex
    have hone : ∀ i, i ≠ i0 → lamA ψ i = 0 := by
      intro i hi
      by_contra h
      have hle : Fintype.card (Supp ψ) ≤ 1 := by omega
      have := (Fintype.card_le_one_iff.mp hle) (⟨i, h⟩ : Supp ψ) (⟨i0, hi0⟩ : Supp ψ)
      exact hi (congrArg Subtype.val this)
    refine ⟨fun a => UA ψ a i0, fun b => c i0 b, fun a b => ?_⟩
    rw [hexp a b, Finset.sum_eq_single i0]
    · intro i _ hi
      rw [hzero i (hone i hi) b, mul_zero]
    · simp
  · push Not at hex
    refine ⟨fun _ => 0, fun _ => 0, fun a b => ?_⟩
    rw [hexp a b]
    simp [hzero _ (hex _)]


/-- Positive weights on the support, reindexed by `Fin r`. -/
noncomputable def LamS (ψ : ιA × ιB → ℂ) (s : Fin (Fintype.card (Supp ψ))) : ℝ :=
  lamA ψ ((Fintype.equivFin (Supp ψ)).symm s).val

lemma LamS_pos (ψ : ιA × ιB → ℂ) (s : Fin (Fintype.card (Supp ψ))) : 0 < LamS ψ s :=
  lt_of_le_of_ne (lamA_nonneg ψ _) (((Fintype.equivFin (Supp ψ)).symm s).2).symm

/-- The isometry onto the support: columns `u_i`, `i ∈ supp ρ_A`. -/
noncomputable def VV (ψ : ιA × ιB → ℂ) : Matrix ιA (Fin (Fintype.card (Supp ψ))) ℂ :=
  fun j s => UA ψ j ((Fintype.equivFin (Supp ψ)).symm s).val

lemma VV_isom (ψ : ιA × ιB → ℂ) : (VV ψ)ᴴ * VV ψ = 1 := by
  ext s s'
  have h := congrFun (congrFun (UA_star_mul ψ) ((Fintype.equivFin (Supp ψ)).symm s).val)
    ((Fintype.equivFin (Supp ψ)).symm s').val
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, VV, Matrix.one_apply]
  rw [h]
  congr 1
  apply propext
  constructor
  · intro h1; exact (Fintype.equivFin (Supp ψ)).symm.injective (Subtype.ext h1)
  · intro h1; rw [h1]

lemma rhoA_VV (ψ : ιA × ιB → ℂ) (b : Fin (Fintype.card (Supp ψ)) → ℂ) :
    rhoA ψ *ᵥ (VV ψ *ᵥ b) = VV ψ *ᵥ (fun s => ((LamS ψ s : ℝ) : ℂ) * b s) := by
  have e : VV ψ *ᵥ b = ∑ s, b s • (fun j => UA ψ j ((Fintype.equivFin (Supp ψ)).symm s).val) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, VV, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have e2 : VV ψ *ᵥ (fun s => ((LamS ψ s : ℝ) : ℂ) * b s) =
      ∑ s, (((LamS ψ s : ℝ) : ℂ) * b s) •
        (fun j => UA ψ j ((Fintype.equivFin (Supp ψ)).symm s).val) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, VV, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [e, e2, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mulVec_smul, rhoA_col, smul_smul, LamS, mul_comm]

/-- Kernel indices. -/
abbrev KerI (ψ : ιA × ιB → ℂ) := {a : ιA // ¬ (lamA ψ a ≠ 0)}

lemma rhoA_ker (ψ : ιA × ιB → ℂ) (a : KerI ψ) :
    rhoA ψ *ᵥ (fun j => UA ψ j a.val) = 0 := by
  rw [rhoA_col]
  have : lamA ψ a.val = 0 := by have := a.2; push Not at this; exact this
  rw [this, Complex.ofReal_zero, zero_smul]

/-- Alice's single-copy outcomes: the support basis `Fin r` and the kernel. -/
abbrev OA (ψ : ιA × ιB → ℂ) := Fin (Fintype.card (Supp ψ)) ⊕ KerI ψ

/-- Alice's measurement vectors for setting `x`. -/
noncomputable def evec (ψ : ιA × ιB → ℂ) (x : Fin 3) : OA ψ → ιA → ℂ
  | Sum.inl t => VV ψ *ᵥ bv (Fintype.card (Supp ψ)) x t
  | Sum.inr a => fun j => UA ψ j a.val

lemma evec_complete (ψ : ιA × ιB → ℂ) (x : Fin 3) (j j' : ιA) :
    ∑ o, evec ψ x o j * star (evec ψ x o j') = if j = j' then 1 else 0 := by
  set r := Fintype.card (Supp ψ)
  have hr0 : 0 < r ∨ r = 0 := Nat.eq_zero_or_pos r |>.symm
  rw [Fintype.sum_sum_type]
  simp only [evec]
  have h1 : ∑ t : Fin r, (VV ψ *ᵥ bv r x t) j * star ((VV ψ *ᵥ bv r x t) j') =
      ∑ s : Fin r, VV ψ j s * star (VV ψ j' s) := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · have : IsEmpty (Fin r) := by rw [hr]; exact Fin.isEmpty'
      simp
    · let B : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun s t => bv r x t s
      have hB : B * Bᴴ = 1 := by
        ext s s'
        simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          bv_complete r hr x, Matrix.one_apply]
      have hcol : ∀ t, VV ψ *ᵥ bv r x t = fun j => (VV ψ * B) j t := by
        intro t; funext j
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, B, Matrix.of_apply]
      simp only [hcol]
      have e1 : ∑ t : Fin r, (VV ψ * B) j t * star ((VV ψ * B) j' t) =
          ((VV ψ * B) * (VV ψ * B)ᴴ) j j' := by
        simp only [Matrix.mul_apply (M := VV ψ * B), Matrix.conjTranspose_apply]
      have e2 : ∑ s : Fin r, VV ψ j s * star (VV ψ j' s) = (VV ψ * (VV ψ)ᴴ) j j' := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun s _ => by rw [Matrix.conjTranspose_apply]
      rw [e1, e2, Matrix.conjTranspose_mul, show VV ψ * B * (Bᴴ * (VV ψ)ᴴ) =
        VV ψ * (B * Bᴴ) * (VV ψ)ᴴ by simp only [Matrix.mul_assoc], hB, Matrix.mul_one]
  rw [h1]
  have h2 : ∑ s : Fin r, VV ψ j s * star (VV ψ j' s) =
      ∑ i : Supp ψ, UA ψ j i.val * star (UA ψ j' i.val) := by
    simp only [VV]
    exact Fintype.sum_equiv (Fintype.equivFin (Supp ψ)).symm _ _ (fun s => rfl)
  rw [h2, Fintype.sum_subtype_add_sum_subtype (fun a => lamA ψ a ≠ 0)
    (fun a => UA ψ j a * star (UA ψ j' a))]
  have h3 := congrFun (congrFun (UA_mul_star ψ) j) j'
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h3
  exact h3


lemma gram_inl (ψ : ιA × ιB → ℂ) (x x' : Fin 3) (t t' : Fin (Fintype.card (Supp ψ))) :
    star (evec ψ x' (Sum.inl t')) ⬝ᵥ (rhoA ψ *ᵥ evec ψ x (Sum.inl t)) =
      ∑ s, star (bv _ x' t' s) * (((LamS ψ s : ℝ) : ℂ) * bv _ x t s) := by
  simp only [evec]
  rw [rhoA_VV, star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, VV_isom,
    Matrix.one_mulVec]
  rfl

lemma gram_inr_left (ψ : ιA × ιB → ℂ) (x x' : Fin 3) (a : KerI ψ) (o' : OA ψ) :
    star (evec ψ x' o') ⬝ᵥ (rhoA ψ *ᵥ evec ψ x (Sum.inr a)) = 0 := by
  simp only [evec]
  rw [rhoA_ker, dotProduct_zero]

lemma gram_inr_right (ψ : ιA × ιB → ℂ) (x x' : Fin 3) (o : OA ψ) (a' : KerI ψ) :
    star (evec ψ x' (Sum.inr a')) ⬝ᵥ (rhoA ψ *ᵥ evec ψ x o) = 0 := by
  rw [dotProduct_mulVec, ← (rhoA_psd ψ).1.eq, ← star_mulVec]
  have : evec ψ x' (Sum.inr a') = fun j => UA ψ j a'.val := rfl
  rw [this, rhoA_ker, star_zero, zero_dotProduct]

end Eigen

/-! ### Strict Cauchy–Schwarz for the weighted form -/

/-- The weighted form `Σ_s conj(q_s) Λ_s p_s`. -/
noncomputable def wf {r : ℕ} (Λ : Fin r → ℝ) (p q : Fin r → ℂ) : ℂ :=
  ∑ s, star (q s) * (((Λ s : ℝ) : ℂ) * p s)

lemma strict_cs {r : ℕ} (hr : 2 ≤ r) (Λ : Fin r → ℝ) (hΛ : ∀ s, 0 < Λ s) (p q : Fin r → ℂ)
    (hp : ∑ s, p s * star (p s) = 1) (hq : ∑ s, q s * star (q s) = 1)
    (hpq : ‖∑ s, p s * star (q s)‖ ^ 2 = 1 / (r : ℝ)) :
    ‖wf Λ p q‖ ^ 2 < (wf Λ p p).re * (wf Λ q q).re := by
  set P : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun s => ((Real.sqrt (Λ s) : ℝ) : ℂ) * p s)
  set Q : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun s => ((Real.sqrt (Λ s) : ℝ) : ℂ) * q s)
  have hsq : ∀ s, ((Real.sqrt (Λ s) : ℝ) : ℂ) * ((Real.sqrt (Λ s) : ℝ) : ℂ) = ((Λ s : ℝ) : ℂ) := by
    intro s; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hΛ s).le]
  have hinner : ∀ (u v : Fin r → ℂ), inner ℂ (WithLp.toLp 2 (fun s => ((Real.sqrt (Λ s) : ℝ) : ℂ) * v s) :
      EuclideanSpace ℂ (Fin r)) (WithLp.toLp 2 (fun s => ((Real.sqrt (Λ s) : ℝ) : ℂ) * u s)) =
      wf Λ u v := by
    intro u v
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [wf, dotProduct, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hsq s]; ring
  have hnorm : ∀ u : Fin r → ℂ, ‖(WithLp.toLp 2 (fun s => ((Real.sqrt (Λ s) : ℝ) : ℂ) * u s) :
      EuclideanSpace ℂ (Fin r))‖ ^ 2 = (wf Λ u u).re := by
    intro u
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.toLp_apply, wf, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hΛ s).le, ← Complex.normSq_eq_norm_sq]
    rw [show star (u s) * (((Λ s : ℝ) : ℂ) * u s) = ((Λ s : ℝ) : ℂ) * (u s * star (u s)) by ring,
      Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- nonvanishing
  have hne : ∀ u : Fin r → ℂ, ∑ s, u s * star (u s) = 1 →
      (WithLp.toLp 2 (fun s => ((Real.sqrt (Λ s) : ℝ) : ℂ) * u s) : EuclideanSpace ℂ (Fin r)) ≠ 0 := by
    intro u hu h0
    have : ∀ s, u s = 0 := by
      intro s
      have := congrArg (fun z : EuclideanSpace ℂ (Fin r) => z s) h0
      simp only [PiLp.toLp_apply, PiLp.zero_apply] at this
      rcases mul_eq_zero.mp this with h | h
      · exfalso
        have : Real.sqrt (Λ s) = 0 := by exact_mod_cast h
        exact (Real.sqrt_pos.mpr (hΛ s)).ne' this
      · exact h
    simp [this] at hu
  have hP := hne p hp
  have hQ := hne q hq
  have hlt : ‖inner ℂ Q P‖ < ‖Q‖ * ‖P‖ := by
    refine lt_of_le_of_ne (norm_inner_le_norm Q P) fun heq => ?_
    obtain ⟨c, hc0, hc⟩ := (norm_inner_eq_norm_iff hQ hP).mp heq
    have hpc : ∀ s, p s = c * q s := by
      intro s
      have := congrArg (fun z : EuclideanSpace ℂ (Fin r) => z s) hc
      simp only [P, Q, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul] at this
      have hs : ((Real.sqrt (Λ s) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hΛ s)).ne'
      apply mul_left_cancel₀ hs
      rw [this]; ring
    have hov : ∑ s, p s * star (q s) = c := by
      simp only [hpc]
      rw [show (∑ s, c * q s * star (q s)) = c * ∑ s, q s * star (q s) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring, hq, mul_one]
    have hc1 : c * star c = 1 := by
      rw [← hp]
      simp only [hpc, star_mul']
      rw [show (∑ s, c * q s * (star c * star (q s))) = c * star c * ∑ s, q s * star (q s) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring, hq, mul_one]
    have hcn : ‖c‖ ^ 2 = 1 := by
      have := congrArg Complex.re hc1
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
      rw [← Complex.normSq_eq_norm_sq]; exact this
    rw [hov, hcn] at hpq
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have : 1 / (r : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h1 : ‖inner ℂ Q P‖ ^ 2 < (‖Q‖ * ‖P‖) ^ 2 :=
    pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  rw [hinner, mul_pow, hnorm, hnorm] at h1
  linarith


lemma re_prod_of_real {k : ℕ} (z : Fin k → ℂ) (hz : ∀ t, (z t).im = 0) :
    (∏ t, z t).re = ∏ t, (z t).re := by
  have : ∏ t, z t = ((∏ t, (z t).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun t _ => (Complex.ext (by simp) (by simp [hz t])).symm
  rw [this, Complex.ofReal_re]

section Main

variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- Single-copy Gram entries of Bob's post-measurement vectors. -/
noncomputable def G1 (ψ : ιA × ιB → ℂ) (x : Fin 3) (o : OA ψ) (x' : Fin 3) (o' : OA ψ) : ℂ :=
  star (postVec ψ (evec ψ x o)) ⬝ᵥ postVec ψ (evec ψ x' o')

lemma uniform_bound (ψ : ιA × ιB → ℂ) (hent : ¬ IsProduct ψ) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ (x x' : Fin 3), x ≠ x' → ∀ o o' : OA ψ,
      ‖G1 ψ x o x' o'‖ ^ 2 ≤ c * (G1 ψ x o x o).re * (G1 ψ x' o' x' o').re := by
  set r := Fintype.card (Supp ψ) with hr
  have hr2 : 2 ≤ r := two_le_card_supp ψ hent
  have hr0 : 0 < r := by omega
  set Λ := LamS ψ
  have hΛ : ∀ s, 0 < Λ s := LamS_pos ψ
  -- the inl/inl entries
  have hG : ∀ x o x' o', G1 ψ x o x' o' = star (evec ψ x' o') ⬝ᵥ (rhoA ψ *ᵥ evec ψ x o) :=
    fun x o x' o' => gram1 ψ _ _
  have hinl : ∀ x x' (t t' : Fin r), G1 ψ x (Sum.inl t) x' (Sum.inl t') =
      wf Λ (bv r x t) (bv r x' t') := by
    intro x x' t t'; rw [hG, gram_inl]; rfl
  have hstrict : ∀ x x' (t t' : Fin r), x ≠ x' →
      ‖wf Λ (bv r x t) (bv r x' t')‖ ^ 2 <
        (wf Λ (bv r x t) (bv r x t)).re * (wf Λ (bv r x' t') (bv r x' t')).re := by
    intro x x' t t' hx
    exact strict_cs hr2 Λ hΛ _ _ (bv_norm r hr0 x t) (bv_norm r hr0 x' t')
      (bv_cross_eq r hr0 x x' hx t t')
  -- the ratio and its maximum
  let T := {q : Fin 3 × Fin 3 × Fin r × Fin r // q.1 ≠ q.2.1}
  let ratio : T → ℝ := fun q =>
    ‖wf Λ (bv r q.1.1 q.1.2.2.1) (bv r q.1.2.1 q.1.2.2.2)‖ ^ 2 /
      ((wf Λ (bv r q.1.1 q.1.2.2.1) (bv r q.1.1 q.1.2.2.1)).re *
        (wf Λ (bv r q.1.2.1 q.1.2.2.2) (bv r q.1.2.1 q.1.2.2.2)).re)
  have hden : ∀ q : T, 0 < (wf Λ (bv r q.1.1 q.1.2.2.1) (bv r q.1.1 q.1.2.2.1)).re *
      (wf Λ (bv r q.1.2.1 q.1.2.2.2) (bv r q.1.2.1 q.1.2.2.2)).re := fun q =>
    lt_of_le_of_lt (sq_nonneg _) (hstrict _ _ _ _ q.2)
  have hratio : ∀ q : T, ratio q < 1 := fun q =>
    (div_lt_one (hden q)).mpr (hstrict _ _ _ _ q.2)
  have hT : Nonempty T := ⟨⟨(0, 1, ⟨0, hr0⟩, ⟨0, hr0⟩), by simp⟩⟩
  obtain ⟨q0, hq0⟩ := Finite.exists_max ratio
  refine ⟨max (ratio q0) 0, le_max_right _ _, max_lt (hratio q0) one_pos, ?_⟩
  intro x x' hx o o'
  have hnn : ∀ y (o : OA ψ), 0 ≤ (G1 ψ y o y o).re := fun y o => Anti3.dot_self_re_nonneg _
  have hcnn : 0 ≤ max (ratio q0) 0 := le_max_right _ _
  rcases o with t | a
  · rcases o' with t' | a'
    · rw [hinl, hinl, hinl]
      have hq : ratio ⟨(x, x', t, t'), hx⟩ ≤ max (ratio q0) 0 := (hq0 _).trans (le_max_left _ _)
      have hd := hden ⟨(x, x', t, t'), hx⟩
      simp only [ratio] at hq hd
      rw [div_le_iff₀ hd] at hq
      linarith
    · have h0 : G1 ψ x (Sum.inl t) x' (Sum.inr a') = 0 := by rw [hG, gram_inr_right]
      rw [h0, norm_zero]
      have := mul_nonneg (mul_nonneg hcnn (hnn x (Sum.inl t))) (hnn x' (Sum.inr a'))
      simpa using this
  · have h0 : G1 ψ x (Sum.inr a) x' o' = 0 := by rw [hG, gram_inr_left]
    rw [h0, norm_zero]
    have := mul_nonneg (mul_nonneg hcnn (hnn x (Sum.inr a))) (hnn x' o')
    simpa using this

end Main

end R2

open R2 QAux in
theorem solution {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) (hψ : IsUnitVec ψ) (hent : ¬ IsProduct ψ) :
    ∃ k : ℕ, 1 ≤ k ∧ IsFullyNonlocalState (pureState (tensorPowBipartite ψ k)) := by
  obtain ⟨c, hc0, hc1, hbound⟩ := uniform_bound ψ hent
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hc1
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; norm_num at hk
    · exact h
  refine ⟨k, hk1, ?_⟩
  let E := Fintype.equivFin (Fin k → OA ψ)
  refine (theorem_2 _ (tensor_density ψ hψ k)).mpr ⟨3, Fintype.card (Fin k → OA ψ),
    fun x o => vecMulVec (EEg k (evec ψ x) (E.symm o)) (star (EEg k (evec ψ x) (E.symm o))),
    fun x => ⟨fun o => posSemidef_vecMulVec_self_star _, ?_⟩, fun α => ?_⟩
  · rw [← EEg_complete k (evec ψ x) (evec_complete ψ x)]
    exact Fintype.sum_equiv E.symm _ _ (fun o => rfl)
  · simp only [QAux.condOp_pure]
    apply Anti3.anti3
    intro a b hab
    simp only [Anti3.Gm, postVec_EEg, dot_prod_g]
    set sa := E.symm (α a)
    set sb := E.symm (α b)
    have hre : ∀ x (s : Fin k → OA ψ),
        (∏ t, star (postVec ψ (evec ψ x (s t))) ⬝ᵥ postVec ψ (evec ψ x (s t))).re =
        ∏ t, (G1 ψ x (s t) x (s t)).re :=
      fun x s => re_prod_of_real _ fun t => Anti3.dot_self_im _
    rw [hre, hre, norm_prod, ← Finset.prod_pow]
    have hnn : ∀ x (s : Fin k → OA ψ), 0 ≤ ∏ t, (G1 ψ x (s t) x (s t)).re :=
      fun x s => Finset.prod_nonneg fun t _ => Anti3.dot_self_re_nonneg _
    calc ∏ t, ‖star (postVec ψ (evec ψ a (sa t))) ⬝ᵥ postVec ψ (evec ψ b (sb t))‖ ^ 2
        ≤ ∏ t, (c * (G1 ψ a (sa t) a (sa t)).re * (G1 ψ b (sb t) b (sb t)).re) :=
          Finset.prod_le_prod (fun t _ => by positivity)
            (fun t _ => hbound a b hab (sa t) (sb t))
      _ = c ^ k * (∏ t, (G1 ψ a (sa t) a (sa t)).re) * ∏ t, (G1 ψ b (sb t) b (sb t)).re := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
      _ ≤ 1 / 4 * (∏ t, (G1 ψ a (sa t) a (sa t)).re) * ∏ t, (G1 ψ b (sb t) b (sb t)).re := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk.le (hnn a sa)) (hnn b sb)
