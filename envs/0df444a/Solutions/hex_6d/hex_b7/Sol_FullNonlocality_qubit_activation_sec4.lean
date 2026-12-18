-- Prove2me | solution 1 for FullNonlocality.qubit_activation_sec4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:37:10.385482+00:00
-- url     : https://prove2.me/submissions/832a6ccc-1722-41ee-a239-311199fe4f1e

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


/-- `1/√2`. -/
noncomputable def hR : ℝ := (Real.sqrt 2)⁻¹

lemma hR_sq : hR ^ 2 = 1 / 2 := by
  rw [hR, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma hR_four : hR ^ 4 = 1 / 4 := by
  rw [show hR ^ 4 = (hR ^ 2) ^ 2 by ring, hR_sq]; norm_num

/-- Single-qubit measurement vectors: `x = 0` (Z basis), `x = 1` (X basis), `x = 2` (Y basis). -/
noncomputable def qv (x : Fin 3) (b : Fin 2) (c : Fin 2) : ℂ :=
  if x = 0 then (if c = b then 1 else 0)
  else (hR : ℂ) * (if c = 0 then 1 else (if x = 1 then 1 else Complex.I) * (-1) ^ (b : ℕ))

lemma qv_complete (x : Fin 3) (c c' : Fin 2) :
    ∑ b, qv x b c * star (qv x b c') = if c = c' then 1 else 0 := by
  have hI : Complex.I * star Complex.I = 1 := by simp [Complex.star_def]
  have hsq : (hR : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, hR_sq]; push_cast; ring
  fin_cases x <;> fin_cases c <;> fin_cases c' <;>
    simp [qv, Fin.sum_univ_two, Complex.star_def] <;> ring_nf <;> simp [hsq, Complex.I_sq] <;>
    norm_num


/-- Alice's product measurement vectors on `k` qubits. -/
noncomputable def EE {k : ℕ} (x : Fin 3) (s : Fin k → Fin 2) : (Fin k → Fin 2) → ℂ :=
  fun i => ∏ t, qv x (s t) (i t)

lemma EE_complete {k : ℕ} (x : Fin 3) :
    ∑ s : Fin k → Fin 2, vecMulVec (EE x s) (star (EE x s)) = 1 := by
  ext i i'
  simp only [Matrix.sum_apply, vecMulVec_apply, EE, Pi.star_apply, star_prod,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t b => qv x b (i t) * star (qv x b (i' t)))]
  simp only [qv_complete, Finset.prod_boole, Matrix.one_apply]
  congr 1
  simp only [Finset.mem_univ, true_implies]
  exact propext ⟨fun h => funext h, fun h t => by rw [h]⟩

/-- Alice's measurement `x` on her `k` qubits, outcomes indexed by `Fin (2^k)`. -/
noncomputable def AA (k : ℕ) (x : Fin 3) (o : Fin (2 ^ k)) :
    Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ :=
  vecMulVec (EE x (finFunctionFinEquiv.symm o)) (star (EE x (finFunctionFinEquiv.symm o)))

lemma AA_povm (k : ℕ) (x : Fin 3) : IsPOVM (AA k x) := by
  refine ⟨fun o => posSemidef_vecMulVec_self_star _, ?_⟩
  rw [← EE_complete x]
  exact Fintype.sum_equiv finFunctionFinEquiv.symm _ _ (fun o => rfl)

/-- Bob's single-qubit (unnormalized) post-measurement vectors. -/
noncomputable def qw (p : ℝ) (x : Fin 3) (b : Fin 2) (c : Fin 2) : ℂ :=
  star (qv x b c) * (Real.sqrt (![p, 1 - p] c) : ℂ)

lemma postVec_EE (p : ℝ) (k : ℕ) (x : Fin 3) (s : Fin k → Fin 2) :
    postVec (tensorPowBipartite (qubitState p) k) (EE x s) = fun j => ∏ t, qw p x (s t) (j t) := by
  funext j
  simp only [postVec, tensorPowBipartite, EE, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t a => star (qv x (s t) a) * qubitState p (a, j t))]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [qubitState, schmidtVec, qw, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma dot_prod {k : ℕ} (f g : Fin k → Fin 2 → ℂ) :
    star (fun j : Fin k → Fin 2 => ∏ t, f t (j t)) ⬝ᵥ (fun j => ∏ t, g t (j t)) =
      ∏ t, (star (f t) ⬝ᵥ g t) := by
  simp only [dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t c => star (f t c) * g t c)]


lemma qw_ip (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin 3) (b : Fin 2) (x' : Fin 3) (b' : Fin 2) :
    star (qw p x b) ⬝ᵥ qw p x' b' =
      (p : ℂ) * (qv x b 0 * star (qv x' b' 0)) + ((1 - p : ℝ) : ℂ) * (qv x b 1 * star (qv x' b' 1)) := by
  simp only [dotProduct, Fin.sum_univ_two, qw, Pi.star_apply, star_mul', star_star,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have e0 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have e1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  linear_combination (qv x b 0 * (starRingEnd ℂ) (qv x' b' 0)) * e0 +
    (qv x b 1 * (starRingEnd ℂ) (qv x' b' 1)) * e1

lemma qw_bound (p : ℝ) (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (x x' : Fin 3) (hx : x ≠ x')
    (b b' : Fin 2) :
    ‖star (qw p x b) ⬝ᵥ qw p x' b'‖ ^ 2 ≤
      p * (star (qw p x b) ⬝ᵥ qw p x b).re * (star (qw p x' b') ⬝ᵥ qw p x' b').re := by
  have hp0 : 0 ≤ p := by linarith
  rw [qw_ip p hp0 hp1, qw_ip p hp0 hp1, qw_ip p hp0 hp1, Complex.sq_norm, Complex.normSq_apply]
  fin_cases x <;> fin_cases x' <;> simp at hx <;> fin_cases b <;> fin_cases b' <;>
    simp [qv, Complex.star_def] <;> ring_nf <;> simp only [hR_sq, hR_four] <;> nlinarith


lemma qubit_norm (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ a : Fin 2, ∑ c : Fin 2, qubitState p (a, c) * star (qubitState p (a, c)) = 1 := by
  simp only [qubitState, schmidtVec, Fin.sum_univ_two, Complex.star_def]
  simp only [Fin.isValue, if_true, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    if_false, mul_zero, add_zero, zero_add, Complex.conj_ofReal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0,
    Real.mul_self_sqrt (by linarith)]
  push_cast; ring

lemma tensor_density (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    IsDensityMatrix (pureState (tensorPowBipartite (qubitState p) k)) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  simp only [pureState, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, tensorPowBipartite, star_prod, ← Finset.prod_mul_distrib]
  have h1 : ∀ i : Fin k → Fin 2, ∑ j : Fin k → Fin 2,
      ∏ t, qubitState p (i t, j t) * star (qubitState p (i t, j t)) =
      ∏ t, ∑ c, qubitState p (i t, c) * star (qubitState p (i t, c)) := fun i =>
    (Fintype.prod_sum (fun t c => qubitState p (i t, c) * star (qubitState p (i t, c)))).symm
  simp only [h1]
  rw [← Fintype.prod_sum (fun t a => ∑ c, qubitState p (a, c) * star (qubitState p (a, c)))]
  exact Finset.prod_eq_one fun t _ => qubit_norm p hp0 hp1

lemma re_prod_of_real {k : ℕ} (z : Fin k → ℂ) (hz : ∀ t, (z t).im = 0) :
    (∏ t, z t).re = ∏ t, (z t).re := by
  have : ∏ t, z t = ((∏ t, (z t).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun t _ => (Complex.ext (by simp) (by simp [hz t])).symm
  rw [this, Complex.ofReal_re]

end QAux

open QAux in
theorem solution :
    (∀ (p : ℝ) (k : ℕ), 1 / 2 ≤ p → p ≤ 1 → 1 ≤ k → Real.sqrt p ^ k ≤ 1 / 2 →
      IsFullyNonlocalState (pureState (tensorPowBipartite (qubitState p) k))) ∧
    (∀ p : ℝ, 1 / 2 ≤ p → p < 1 → ∃ k : ℕ, 1 ≤ k ∧ Real.sqrt p ^ k ≤ 1 / 2) := by
  constructor
  · intro p k hp hp1 hk hpk
    have hp0 : 0 ≤ p := by linarith
    refine (theorem_2 _ (tensor_density p hp0 hp1 k)).mpr ⟨3, 2 ^ k, AA k, AA_povm k, fun α => ?_⟩
    set φ : Fin 3 → (Fin k → Fin 2) → ℂ := fun x =>
      postVec (tensorPowBipartite (qubitState p) k) (EE x (finFunctionFinEquiv.symm (α x))) with hφ
    have hfam : (fun x => condOp (pureState (tensorPowBipartite (qubitState p) k)) (AA k x (α x))) =
        fun x => vecMulVec (φ x) (star (φ x)) := by
      funext x
      simp only [AA, condOp_pure, hφ]
    rw [hfam]
    apply Anti3.anti3
    intro a b hab
    have hφe : ∀ x, φ x = fun j => ∏ t, qw p x (finFunctionFinEquiv.symm (α x) t) (j t) :=
      fun x => postVec_EE p k x _
    simp only [Anti3.Gm, hφe, dot_prod]
    set sa := finFunctionFinEquiv.symm (α a)
    set sb := finFunctionFinEquiv.symm (α b)
    have hre : ∀ x (s : Fin k → Fin 2), (∏ t, star (qw p x (s t)) ⬝ᵥ qw p x (s t)).re =
        ∏ t, (star (qw p x (s t)) ⬝ᵥ qw p x (s t)).re :=
      fun x s => re_prod_of_real _ fun t => Anti3.dot_self_im _
    rw [hre, hre, norm_prod, ← Finset.prod_pow]
    have hnn : ∀ x (s : Fin k → Fin 2), 0 ≤ ∏ t, (star (qw p x (s t)) ⬝ᵥ qw p x (s t)).re :=
      fun x s => Finset.prod_nonneg fun t _ => Anti3.dot_self_re_nonneg _
    calc ∏ t, ‖star (qw p a (sa t)) ⬝ᵥ qw p b (sb t)‖ ^ 2
        ≤ ∏ t, (p * (star (qw p a (sa t)) ⬝ᵥ qw p a (sa t)).re *
            (star (qw p b (sb t)) ⬝ᵥ qw p b (sb t)).re) :=
          Finset.prod_le_prod (fun t _ => by positivity)
            (fun t _ => qw_bound p hp hp1 a b hab (sa t) (sb t))
      _ = p ^ k * (∏ t, (star (qw p a (sa t)) ⬝ᵥ qw p a (sa t)).re) *
            ∏ t, (star (qw p b (sb t)) ⬝ᵥ qw p b (sb t)).re := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
      _ ≤ 1 / 4 * (∏ t, (star (qw p a (sa t)) ⬝ᵥ qw p a (sa t)).re) *
            ∏ t, (star (qw p b (sb t)) ⬝ᵥ qw p b (sb t)).re := by
          have hpk' : p ^ k ≤ 1 / 4 := by
            have e : p ^ k = (Real.sqrt p ^ k) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hp0]
            rw [e]
            have h0 : 0 ≤ Real.sqrt p ^ k := pow_nonneg (Real.sqrt_nonneg _) _
            nlinarith
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpk' (hnn a sa)) (hnn b sb)
  · intro p hp hp1
    have hs : Real.sqrt p < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hs
    refine ⟨n, ?_, hn.le⟩
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num at hn
    · exact h
