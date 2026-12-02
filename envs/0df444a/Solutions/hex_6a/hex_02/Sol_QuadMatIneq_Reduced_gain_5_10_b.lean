-- Prove2me | solution 1 for QuadMatIneq.Reduced.gain_5_10_b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:26:54.162051+00:00
-- url     : https://prove2.me/submissions/df1b4d47-425c-4b83-aeff-33de392fe698

import Mathlib
import Definitions.hex_b4.hex_79.Def_QuadMatIneq_Reduced_QMI
import Definitions.hex_aa.hex_23.Def_QuadMatIneq_Reduced_Data

open Matrix QuadMatIneq.Reduced

namespace QMIRedAux

lemma hermitian_generalized_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hG : G.IsHermitian) :
    ∃ C : Matrix ι ι ℝ, Cᵀ = C ∧ G * C = C * G ∧ G * C * G = G ∧ C * G * C = C := by
  let φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hG.eigenvectorUnitary
  let d := hG.eigenvalues
  have hspec : G = φ (diagonal d) := by
    simpa [φ, d] using hG.spectral_theorem
  have hde : diagonal d * diagonal (fun i => (d i)⁻¹) =
      diagonal (fun i => (d i)⁻¹) * diagonal d := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hded : diagonal d * diagonal (fun i => (d i)⁻¹) * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : d i = 0 <;> simp [hi]
  have hede : diagonal (fun i => (d i)⁻¹) * diagonal d *
      diagonal (fun i => (d i)⁻¹) = diagonal (fun i => (d i)⁻¹) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : d i = 0 <;> simp [hi]
  refine ⟨φ (diagonal (fun i => (d i)⁻¹)), ?_, ?_, ?_, ?_⟩
  · have hh : (φ (diagonal (fun i => (d i)⁻¹))).IsHermitian := by
      change star (φ (diagonal (fun i => (d i)⁻¹))) = _
      rw [← map_star]
      congr 1
      exact isHermitian_diagonal_of_self_adjoint _ (by rfl)
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hh
  · rw [hspec, ← map_mul, ← map_mul, hde]
  · rw [hspec, ← map_mul, ← map_mul, hded]
  · rw [hspec, ← map_mul, ← map_mul, hede]

lemma exists_moore_penrose {ι σ : Type*} [Fintype ι] [Fintype σ]
    [DecidableEq ι] [DecidableEq σ] (B : Matrix σ ι ℝ) :
    ∃ X : Matrix ι σ ℝ, IsMoorePenrose B X := by
  obtain ⟨C, hCt, hcomm, hgcg, hcgc⟩ :=
    hermitian_generalized_inverse (Bᵀ * B) (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self B)
  have hbcg : B * C * (Bᵀ * B) = B := by
    have hgzero : (Bᵀ * B) * (C * (Bᵀ * B) - 1) = 0 := by
      rw [mul_sub, ← mul_assoc, hgcg, Matrix.mul_one, sub_self]
    have hbzero : B * (C * (Bᵀ * B) - 1) = 0 := by
      exact (conjTranspose_mul_self_mul_eq_zero B _).mp
        (by simpa only [conjTranspose_eq_transpose_of_trivial] using hgzero)
    have := hbzero
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at this
    exact this
  refine ⟨C * Bᵀ, ?_, ?_, ?_, ?_⟩
  · simpa only [IsMoorePenrose, Matrix.mul_assoc] using hbcg
  · calc
      C * Bᵀ * B * (C * Bᵀ) = (C * (Bᵀ * B) * C) * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = C * Bᵀ := by rw [hcgc]
  · simp only [transpose_mul, transpose_transpose, hCt]
    simp only [Matrix.mul_assoc]
  · simp only [transpose_mul, transpose_transpose, hCt]
    simpa only [Matrix.mul_assoc] using hcomm

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
set_option linter.unusedSectionVars false

lemma pinv_spec (A : Matrix a b ℝ) : IsMoorePenrose A (pinv A) :=
  Classical.epsilon_spec (exists_moore_penrose A)

lemma mp_unique {A : Matrix a b ℝ} {X Y : Matrix b a ℝ} (hX : IsMoorePenrose A X)
    (hY : IsMoorePenrose A Y) : X = Y := by
  obtain ⟨hX1, hX2, hX3, hX4⟩ := hX
  obtain ⟨hY1, hY2, hY3, hY4⟩ := hY
  have e1 : Aᵀ = Aᵀ * (A * Y) := by
    calc Aᵀ = (A * Y * A)ᵀ := by rw [hY1]
      _ = Aᵀ * (A * Y)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ * (A * Y) := by rw [hY3]
  have e2 : Aᵀ = (X * A) * Aᵀ := by
    calc Aᵀ = (A * X * A)ᵀ := by rw [hX1]
      _ = (X * A)ᵀ * Aᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = (X * A) * Aᵀ := by rw [hX4]
  have hXe : X = X * A * Y := by
    calc X = X * (A * X) := by rw [← Matrix.mul_assoc, hX2]
      _ = X * (A * X)ᵀ := by rw [hX3]
      _ = X * Xᵀ * Aᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = X * Xᵀ * (Aᵀ * (A * Y)) := by rw [← e1]
      _ = X * (A * X)ᵀ * A * Y := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = X * (A * X) * A * Y := by rw [hX3]
      _ = (X * A * X) * A * Y := by simp only [Matrix.mul_assoc]
      _ = X * A * Y := by rw [hX2]
  have hYe : Y = X * A * Y := by
    calc Y = (Y * A) * Y := by rw [hY2]
      _ = (Y * A)ᵀ * Y := by rw [hY4]
      _ = Aᵀ * Yᵀ * Y := by simp only [transpose_mul]
      _ = (X * A) * Aᵀ * Yᵀ * Y := by rw [← e2]
      _ = X * A * (Y * A)ᵀ * Y := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = X * A * (Y * A) * Y := by rw [hY4]
      _ = X * A * (Y * A * Y) := by simp only [Matrix.mul_assoc]
      _ = X * A * Y := by rw [hY2]
  rw [hXe, ← hYe]

lemma pinv_eq_of {A : Matrix a b ℝ} {X : Matrix b a ℝ} (hX : IsMoorePenrose A X) :
    pinv A = X := mp_unique (pinv_spec A) hX

lemma pinv_transpose (A : Matrix a b ℝ) : (pinv A)ᵀ = pinv Aᵀ := by
  obtain ⟨h1, h2, h3, h4⟩ := pinv_spec A
  symm
  apply pinv_eq_of
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [transpose_mul, Matrix.mul_assoc] using congrArg transpose h1
  · simpa only [transpose_mul, Matrix.mul_assoc] using congrArg transpose h2
  · rw [← transpose_mul, h4]; exact h4
  · rw [← transpose_mul, h3]; exact h3

lemma pinv_symm {A : Matrix a a ℝ} (hA : Aᵀ = A) : (pinv A)ᵀ = pinv A := by
  rw [pinv_transpose, hA]

lemma pinv_neg (A : Matrix a b ℝ) : pinv (-A) = -pinv A := by
  obtain ⟨h1, h2, h3, h4⟩ := pinv_spec A
  apply pinv_eq_of
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, h3, h4]

lemma pinv_eq_inv {A : Matrix a a ℝ} (hA : IsUnit A) : pinv A = A⁻¹ := by
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  apply pinv_eq_of
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
  · rw [Matrix.mul_nonsing_inv _ hd, transpose_one]
  · rw [Matrix.nonsing_inv_mul _ hd, transpose_one]

end QMIRedAux
namespace QMIRedAux
open QuadMatIneq.Stabilization (Xplus Xminus)
variable {n m T : ℕ}

/-- `H(x,v) = xᵀΓx + 2xᵀΘv − vᵀFv`. -/
def H {ι τ : Type*} [Fintype ι] [Fintype τ] (Γ : Matrix ι ι ℝ) (Θ : Matrix ι τ ℝ)
    (F : Matrix τ τ ℝ) (x : ι → ℝ) (v : τ → ℝ) : ℝ :=
  x ⬝ᵥ (Γ *ᵥ x) + 2 * (x ⬝ᵥ (Θ *ᵥ v)) - v ⬝ᵥ (F *ᵥ v)

lemma qf_sub {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (p q : ι → ℝ) :
    (p - q) ⬝ᵥ (M *ᵥ (p - q)) = p ⬝ᵥ (M *ᵥ p) - 2 * (p ⬝ᵥ (M *ᵥ q)) + q ⬝ᵥ (M *ᵥ q) := by
  have hc : q ⬝ᵥ (M *ᵥ p) = p ⬝ᵥ (M *ᵥ q) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
  linarith

lemma dot_mulVec_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) : x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

lemma qf_mul_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Matrix ι κ ℝ)
    (M : Matrix κ κ ℝ) (w : ι → ℝ) :
    w ⬝ᵥ ((D * M * Dᵀ) *ᵥ w) = (Dᵀ *ᵥ w) ⬝ᵥ (M *ᵥ (Dᵀ *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_transpose]

lemma qf_inr {ι κ : Type*} [Fintype ι] [Fintype κ] (Φ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (v : κ → ℝ) :
    (Sum.elim (0 : ι → ℝ) v) ⬝ᵥ (Φ *ᵥ Sum.elim (0 : ι → ℝ) v) = v ⬝ᵥ (Φ.toBlocks₂₂ *ᵥ v) := by
  conv_lhs => rw [← fromBlocks_toBlocks Φ]
  rw [fromBlocks_mulVec]
  simp [sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, dotProduct_neg]

lemma Theta_mulVec (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (v : Fin T → ℝ) :
    Theta Φ X *ᵥ v = IXplus X *ᵥ (Φ *ᵥ Sum.elim (0 : Fin n → ℝ) v) := by
  conv_rhs => rw [← fromBlocks_toBlocks Φ]
  rw [fromBlocks_mulVec]
  simp [Theta, IXplus, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, dotProduct_neg, add_mulVec, ← mulVec_mulVec]

lemma dataFactor_transpose_mulVec (X : Matrix (Fin n) (Fin (T + 1)) ℝ)
    (Um : Matrix (Fin m) (Fin T) ℝ) (x y : Fin n → ℝ) (u : Fin m → ℝ) (t : Fin n → ℝ) :
    (dataFactor X Um)ᵀ *ᵥ Sum.elim (Sum.elim x y) (Sum.elim u t) =
      (IXplus X)ᵀ *ᵥ x - Sum.elim (0 : Fin n → ℝ) ((Xminus X)ᵀ *ᵥ y + Umᵀ *ᵥ u) := by
  ext (i | i)
  · simp [dataFactor, IXplus, transpose_fromRows, fromBlocks_transpose, transpose_fromCols,
      fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, dotProduct_neg]
  · simp [dataFactor, IXplus, transpose_fromRows, fromBlocks_transpose, transpose_fromCols,
      fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, dotProduct_neg, mulVec_neg]
    ring

lemma dataFactor2_transpose_mulVec (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (x y : Fin n → ℝ) :
    (dataFactor2 X)ᵀ *ᵥ Sum.elim x y =
      (IXplus X)ᵀ *ᵥ x - Sum.elim (0 : Fin n → ℝ) ((Xminus X)ᵀ *ᵥ y) := by
  ext (i | i)
  · simp [dataFactor2, IXplus, fromBlocks_transpose, transpose_fromCols,
      fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, dotProduct_neg]
  · simp [dataFactor2, IXplus, fromBlocks_transpose, transpose_fromCols,
      fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, dotProduct_neg, mulVec_neg]
    ring

/-- the key expansion: `qf Φ (IXᵀx − (0,v)) = xᵀ IX Φ IXᵀ x − 2 xᵀΘv + vᵀΦ₂₂v`. -/
lemma qf_data (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ) (hΦ : Φᵀ = Φ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (x : Fin n → ℝ) (v : Fin T → ℝ) :
    ((IXplus X)ᵀ *ᵥ x - Sum.elim (0 : Fin n → ℝ) v) ⬝ᵥ (Φ *ᵥ ((IXplus X)ᵀ *ᵥ x - Sum.elim (0 : Fin n → ℝ) v)) =
      x ⬝ᵥ ((IXplus X * Φ * (IXplus X)ᵀ) *ᵥ x) - 2 * (x ⬝ᵥ (Theta Φ X *ᵥ v)) +
        v ⬝ᵥ (Φ.toBlocks₂₂ *ᵥ v) := by
  rw [qf_sub Φ hΦ, qf_inr, qf_mul_transpose, Theta_mulVec, dot_mulVec_transpose (IXplus X)]

lemma Gamma_form (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Gamma Φ X P β *ᵥ x) = x ⬝ᵥ ((P - β • 1) *ᵥ x) -
      x ⬝ᵥ ((IXplus X * Φ * (IXplus X)ᵀ) *ᵥ x) := by
  simp only [Gamma, sub_mulVec, dotProduct_sub]

/-- The quadratic form of the LMI (5.5). -/
lemma form55 (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ) (hΦ : Φᵀ = Φ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (Um : Matrix (Fin m) (Fin T) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ) (β : ℝ)
    (x y : Fin n → ℝ) (u : Fin m → ℝ) (t : Fin n → ℝ) :
    Sum.elim (Sum.elim x y) (Sum.elim u t) ⬝ᵥ
        (lmi55 Φ X Um P L β *ᵥ Sum.elim (Sum.elim x y) (Sum.elim u t)) =
      H (Gamma Φ X P β) (Theta Φ X) Φ.toBlocks₂₂ x ((Xminus X)ᵀ *ᵥ y + Umᵀ *ᵥ u)
        - y ⬝ᵥ (P *ᵥ y) - 2 * (u ⬝ᵥ (L *ᵥ y)) + 2 * (u ⬝ᵥ (L *ᵥ t)) + t ⬝ᵥ (P *ᵥ t) := by
  rw [lmi55, sub_mulVec, dotProduct_sub, qf_mul_transpose, dataFactor_transpose_mulVec,
    qf_data Φ hΦ, H, Gamma_form]
  have h1 : y ⬝ᵥ (Lᵀ *ᵥ u) = u ⬝ᵥ (L *ᵥ y) := by
    rw [dot_mulVec_transpose, transpose_transpose, dotProduct_comm]
  have h2 : t ⬝ᵥ (Lᵀ *ᵥ u) = u ⬝ᵥ (L *ᵥ t) := by
    rw [dot_mulVec_transpose, transpose_transpose, dotProduct_comm]
  simp [blk55, fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, dotProduct_neg, mulVec_neg,
    dotProduct_add, dotProduct_neg, sub_mulVec, h1, h2]
  ring

/-- The quadratic form of the LMI (5.9b). -/
lemma form59b (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ) (hΦ : Φᵀ = Φ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (x y : Fin n → ℝ) :
    Sum.elim x y ⬝ᵥ (lmi59b Φ X P β *ᵥ Sum.elim x y) =
      H (Gamma Φ X P β) (Theta Φ X) Φ.toBlocks₂₂ x ((Xminus X)ᵀ *ᵥ y) - y ⬝ᵥ (P *ᵥ y) := by
  rw [lmi59b, sub_mulVec, dotProduct_sub, qf_mul_transpose, dataFactor2_transpose_mulVec,
    qf_data Φ hΦ, H, Gamma_form]
  simp [fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, dotProduct_neg, mulVec_neg]
  ring

end QMIRedAux

namespace QMIRedAux

section Core

set_option linter.unusedSectionVars false
variable {ι τ μ : Type*} [Fintype ι] [Fintype τ] [Fintype μ]
  [DecidableEq ι] [DecidableEq τ] [DecidableEq μ]

lemma comm_of_symm {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) (hM : Mᵀ = M) (p q : κ → ℝ) :
    q ⬝ᵥ (M *ᵥ p) = p ⬝ᵥ (M *ᵥ q) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

lemma mulVec_dot {κ κ' : Type*} [Fintype κ] [Fintype κ'] (A : Matrix κ κ' ℝ) (x : κ' → ℝ)
    (y : κ → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dot_mulVec_transpose, dotProduct_comm]

variable (Γ : Matrix ι ι ℝ) (Θ : Matrix ι τ ℝ) (F : Matrix τ τ ℝ)

/-- completing the square, given the range condition `ΓΓ†Θv = Θv`. -/
lemma H_complete (hΓ : Γᵀ = Γ) (x : ι → ℝ) (v : τ → ℝ)
    (hr : Γ *ᵥ (pinv Γ *ᵥ (Θ *ᵥ v)) = Θ *ᵥ v) :
    H Γ Θ F x v = (x + pinv Γ *ᵥ (Θ *ᵥ v)) ⬝ᵥ (Γ *ᵥ (x + pinv Γ *ᵥ (Θ *ᵥ v)))
      - v ⬝ᵥ ((F + Θᵀ * pinv Γ * Θ) *ᵥ v) := by
  set g := pinv Γ *ᵥ (Θ *ᵥ v)
  have h1 : g ⬝ᵥ (Γ *ᵥ x) = x ⬝ᵥ (Γ *ᵥ g) := comm_of_symm Γ hΓ x g
  have h2 : v ⬝ᵥ ((Θᵀ * pinv Γ * Θ) *ᵥ v) = g ⬝ᵥ (Θ *ᵥ v) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_transpose, transpose_transpose,
      dotProduct_comm]
  simp only [H, mulVec_add, dotProduct_add, add_dotProduct, add_mulVec, h1, h2, hr]
  ring

lemma H_min (hΓ : Γᵀ = Γ) (v : τ → ℝ) :
    H Γ Θ F (-(pinv Γ *ᵥ (Θ *ᵥ v))) v = - (v ⬝ᵥ ((F + Θᵀ * pinv Γ * Θ) *ᵥ v)) := by
  obtain ⟨-, h2, -, -⟩ := pinv_spec Γ
  have hG : (pinv Γ)ᵀ = pinv Γ := pinv_symm hΓ
  set w := Θ *ᵥ v
  have e1 : (pinv Γ *ᵥ w) ⬝ᵥ (Γ *ᵥ (pinv Γ *ᵥ w)) = w ⬝ᵥ (pinv Γ *ᵥ w) := by
    rw [mulVec_dot, hG, mulVec_mulVec, mulVec_mulVec, h2]
  have e2 : v ⬝ᵥ ((Θᵀ * pinv Γ * Θ) *ᵥ v) = w ⬝ᵥ (pinv Γ *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_transpose, transpose_transpose]
  have e3 : (pinv Γ *ᵥ w) ⬝ᵥ w = w ⬝ᵥ (pinv Γ *ᵥ w) := dotProduct_comm _ _
  simp only [H, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, add_mulVec,
    dotProduct_add, e1, e2]
  rw [show (pinv Γ *ᵥ w) ⬝ᵥ (Θ *ᵥ v) = w ⬝ᵥ (pinv Γ *ᵥ w) from e3]
  ring

lemma H_zero (x : ι → ℝ) : H Γ Θ F x 0 = x ⬝ᵥ (Γ *ᵥ x) := by simp [H]

lemma H_smul (s : ℝ) (c : ι → ℝ) (hc : Γ *ᵥ c = 0) (v : τ → ℝ) :
    H Γ Θ F (s • c) v = 2 * s * (c ⬝ᵥ (Θ *ᵥ v)) - v ⬝ᵥ (F *ᵥ v) := by
  simp [H, mulVec_smul, hc, smul_dotProduct]
  ring

/-- range condition from nonnegativity of `H(·, v)`. -/
lemma range_of_nonneg (hΓ : Γᵀ = Γ) (v : τ → ℝ) (hv : ∀ x, 0 ≤ H Γ Θ F x v) :
    Γ *ᵥ (pinv Γ *ᵥ (Θ *ᵥ v)) = Θ *ᵥ v := by
  obtain ⟨h1, -, h3, -⟩ := pinv_spec Γ
  have hG : (pinv Γ)ᵀ = pinv Γ := pinv_symm hΓ
  have hcomm : pinv Γ * Γ = Γ * pinv Γ := by
    calc pinv Γ * Γ = (Γ * pinv Γ)ᵀ := by rw [transpose_mul, hΓ, hG]
      _ = Γ * pinv Γ := h3
  have hGGG : Γ * Γ * pinv Γ = Γ := by
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, h1]
  set c := Θ *ᵥ v - Γ *ᵥ (pinv Γ *ᵥ (Θ *ᵥ v)) with hcdef
  have hc : Γ *ᵥ c = 0 := by
    rw [hcdef, mulVec_sub]
    generalize Θ *ᵥ v = w
    rw [mulVec_mulVec, mulVec_mulVec, hGGG, sub_self]
  have hcΘ : c ⬝ᵥ (Θ *ᵥ v) = 0 := by
    by_contra hne
    set a := c ⬝ᵥ (Θ *ᵥ v)
    set b := v ⬝ᵥ (F *ᵥ v)
    have := hv ((-(b ^ 2 + 1) / a) • c)
    rw [H_smul Γ Θ F _ c hc v] at this
    have e : 2 * (-(b ^ 2 + 1) / a) * a = -2 * (b ^ 2 + 1) := by field_simp
    rw [e] at this
    nlinarith [sq_nonneg (b + 1/4)]
  have hcc : c ⬝ᵥ c = 0 := by
    have : c ⬝ᵥ (Γ *ᵥ (pinv Γ *ᵥ (Θ *ᵥ v))) = 0 := by
      rw [dot_mulVec_transpose, hΓ, hc, zero_dotProduct]
    calc c ⬝ᵥ c = c ⬝ᵥ (Θ *ᵥ v) - c ⬝ᵥ (Γ *ᵥ (pinv Γ *ᵥ (Θ *ᵥ v))) := by
          conv_lhs => rw [hcdef]
          rw [dotProduct_sub]
      _ = 0 := by rw [hcΘ, this, sub_zero]
  have := dotProduct_self_eq_zero.mp hcc
  rw [hcdef, sub_eq_zero] at this
  exact this.symm

end Core

end QMIRedAux

namespace QMIRedAux

section Main

set_option linter.unusedSectionVars false
variable {ι τ μ : Type*} [Fintype ι] [Fintype τ] [Fintype μ]
  [DecidableEq ι] [DecidableEq τ] [DecidableEq μ]
variable (Γ : Matrix ι ι ℝ) (Θ : Matrix ι τ ℝ) (F : Matrix τ τ ℝ)
  (Xm : Matrix ι τ ℝ) (Um : Matrix μ τ ℝ) (P : Matrix ι ι ℝ)

/-- `Y = F + Θᵀ Γ† Θ`. -/
noncomputable def Ymat : Matrix τ τ ℝ := F + Θᵀ * pinv Γ * Θ

/-- the gain `K = (U Y Xᵀ)(X Y Xᵀ)†`. -/
noncomputable def gainK : Matrix μ ι ℝ :=
  (Um * Ymat Γ Θ F * Xmᵀ) * pinv (Xm * Ymat Γ Θ F * Xmᵀ)

/-- the scalar form of the LMI (5.5) in terms of `H`. -/
def form (L : Matrix μ ι ℝ) (x y : ι → ℝ) (u : μ → ℝ) (t : ι → ℝ) : ℝ :=
  H Γ Θ F x (Xmᵀ *ᵥ y + Umᵀ *ᵥ u) - y ⬝ᵥ (P *ᵥ y) - 2 * (u ⬝ᵥ (L *ᵥ y)) +
    2 * (u ⬝ᵥ (L *ᵥ t)) + t ⬝ᵥ (P *ᵥ t)

lemma Ymat_symm (hΓ : Γᵀ = Γ) (hF : Fᵀ = F) : (Ymat Γ Θ F)ᵀ = Ymat Γ Θ F := by
  simp [Ymat, transpose_add, transpose_mul, pinv_symm hΓ, hF, Matrix.mul_assoc]

/-- the decomposition of the form of (5.5) at `L = KP` into four squares. -/
lemma form_decomp (hΓ : Γᵀ = Γ) (hF : Fᵀ = F) (hP : Pᵀ = P) (K : Matrix μ ι ℝ)
    (hKa : K * (Xm * Ymat Γ Θ F * Xmᵀ) = Um * Ymat Γ Θ F * Xmᵀ)
    (x y : ι → ℝ) (u : μ → ℝ) (t : ι → ℝ)
    (hr : Γ *ᵥ (pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ y + Umᵀ *ᵥ u))) = Θ *ᵥ (Xmᵀ *ᵥ y + Umᵀ *ᵥ u)) :
    form Γ Θ F Xm Um P (K * P) x y u t =
      (x + pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ y + Umᵀ *ᵥ u))) ⬝ᵥ
          (Γ *ᵥ (x + pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ y + Umᵀ *ᵥ u))))
      + (-((Xmᵀ *ᵥ (y + Kᵀ *ᵥ u)) ⬝ᵥ (Ymat Γ Θ F *ᵥ (Xmᵀ *ᵥ (y + Kᵀ *ᵥ u))))
          - (y + Kᵀ *ᵥ u) ⬝ᵥ (P *ᵥ (y + Kᵀ *ᵥ u)))
      + (-((Xmᵀ *ᵥ (-(Kᵀ *ᵥ u)) + Umᵀ *ᵥ u) ⬝ᵥ
          (Ymat Γ Θ F *ᵥ (Xmᵀ *ᵥ (-(Kᵀ *ᵥ u)) + Umᵀ *ᵥ u))))
      + (t + Kᵀ *ᵥ u) ⬝ᵥ (P *ᵥ (t + Kᵀ *ᵥ u)) := by
  have hY := Ymat_symm Γ Θ F hΓ hF
  set Y := Ymat Γ Θ F with hYdef
  have hHc := H_complete Γ Θ F hΓ x _ hr
  unfold form
  rw [hHc]
  rw [show F + Θᵀ * pinv Γ * Θ = Y from rfl]
  set k := Kᵀ *ᵥ u with hk
  set v := Xmᵀ *ᵥ y + Umᵀ *ᵥ u with hv
  set d := Xmᵀ *ᵥ (-k) + Umᵀ *ᵥ u with hd
  have hv' : v = Xmᵀ *ᵥ (y + k) + d := by
    rw [hv, hd, mulVec_add, mulVec_neg]; abel
  -- the cross term vanishes
  have hcross : (Xmᵀ *ᵥ (y + k)) ⬝ᵥ (Y *ᵥ d) = 0 := by
    rw [mulVec_dot, transpose_transpose, hd, hk]
    simp only [mulVec_add, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]
    have e : Xm * (Y * Umᵀ) = Xm * (Y * (Xmᵀ * Kᵀ)) := by
      have := congrArg transpose hKa
      simp only [transpose_mul, transpose_transpose, hY] at this
      rw [← this]; simp only [Matrix.mul_assoc]
    rw [e, neg_add_cancel, dotProduct_zero]
  set p := Xmᵀ *ᵥ (y + k) with hp
  have hsplit : v ⬝ᵥ (Y *ᵥ v) = p ⬝ᵥ (Y *ᵥ p) +
      2 * (p ⬝ᵥ (Y *ᵥ d)) + d ⬝ᵥ (Y *ᵥ d) := by
    rw [hv']
    have := comm_of_symm Y hY p d
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    linarith
  have hL1 : u ⬝ᵥ ((K * P) *ᵥ y) = k ⬝ᵥ (P *ᵥ y) := by
    rw [← mulVec_mulVec, dot_mulVec_transpose]
  have hL2 : u ⬝ᵥ ((K * P) *ᵥ t) = k ⬝ᵥ (P *ᵥ t) := by
    rw [← mulVec_mulVec, dot_mulVec_transpose]
  have c1 := comm_of_symm P hP y k
  have c2 := comm_of_symm P hP t k
  rw [hsplit, hcross, hL1, hL2]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  linarith

lemma star_real {κ : Type*} (x : κ → ℝ) : star x = x := by
  funext i; simp

lemma qXm (Y : Matrix τ τ ℝ) (y : ι → ℝ) :
    (Xmᵀ *ᵥ y) ⬝ᵥ (Y *ᵥ (Xmᵀ *ᵥ y)) = y ⬝ᵥ ((Xm * Y * Xmᵀ) *ᵥ y) := by
  rw [mulVec_dot, transpose_transpose, mulVec_mulVec, mulVec_mulVec]

lemma H_min' (hΓ : Γᵀ = Γ) (v : τ → ℝ) :
    -(v ⬝ᵥ (Ymat Γ Θ F *ᵥ v)) = H Γ Θ F (-(pinv Γ *ᵥ (Θ *ᵥ v))) v :=
  (H_min Γ Θ F hΓ v).symm

lemma a_isUnit (hΓ : Γᵀ = Γ) (hP : P.PosDef)
    (h2 : ∀ x y, y ⬝ᵥ (P *ᵥ y) ≤ H Γ Θ F x (Xmᵀ *ᵥ y)) :
    IsUnit (Xm * Ymat Γ Θ F * Xmᵀ) := by
  apply mulVec_injective_iff_isUnit.1
  intro y1 y2 hy
  by_contra hne
  have hy0 : y1 - y2 ≠ 0 := sub_ne_zero.mpr hne
  have hz : (Xm * Ymat Γ Θ F * Xmᵀ) *ᵥ (y1 - y2) = 0 := by
    rw [mulVec_sub]; exact sub_eq_zero.mpr hy
  have h := h2 (-(pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ (y1 - y2))))) (y1 - y2)
  rw [← H_min' Γ Θ F hΓ, qXm, hz, dotProduct_zero, neg_zero] at h
  have hpos := hP.dotProduct_mulVec_pos hy0
  rw [star_real] at hpos
  linarith

lemma gainK_spec (hΓ : Γᵀ = Γ) (hP : P.PosDef)
    (h2 : ∀ x y, y ⬝ᵥ (P *ᵥ y) ≤ H Γ Θ F x (Xmᵀ *ᵥ y)) :
    gainK Γ Θ F Xm Um * (Xm * Ymat Γ Θ F * Xmᵀ) = Um * Ymat Γ Θ F * Xmᵀ := by
  have hU := a_isUnit Γ Θ F Xm P hΓ hP h2
  have hd : IsUnit (Xm * Ymat Γ Θ F * Xmᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  rw [gainK, Matrix.mul_assoc, pinv_eq_inv hU, nonsing_inv_mul _ hd, Matrix.mul_one]

lemma H_at_zero_vec (x : ι → ℝ) :
    H Γ Θ F x (Xmᵀ *ᵥ (0 : ι → ℝ) + Umᵀ *ᵥ (0 : μ → ℝ)) = x ⬝ᵥ (Γ *ᵥ x) := by
  simp [H]

/-- Core of Theorem 5.3(a): under the two reduced inequalities, the gain `K` makes the form of
(5.5) with `L = KP` nonnegative. -/
theorem core_a (hΓ : Γᵀ = Γ) (hF : Fᵀ = F) (hP : P.PosDef)
    (h1 : ∀ x y u, 0 ≤ H Γ Θ F x (Xmᵀ *ᵥ y + Umᵀ *ᵥ u))
    (h2 : ∀ x y, y ⬝ᵥ (P *ᵥ y) ≤ H Γ Θ F x (Xmᵀ *ᵥ y)) :
    ∀ x y u t, 0 ≤ form Γ Θ F Xm Um P (gainK Γ Θ F Xm Um * P) x y u t := by
  intro x y u t
  have hPs : Pᵀ = P := by
    have := hP.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hr := range_of_nonneg Γ Θ F hΓ (Xmᵀ *ᵥ y + Umᵀ *ᵥ u) (fun x' => h1 x' y u)
  rw [form_decomp Γ Θ F Xm Um P hΓ hF hPs _ (gainK_spec Γ Θ F Xm Um P hΓ hP h2) x y u t hr]
  set K := gainK Γ Θ F Xm Um
  have t1 := h1 (x + pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ y + Umᵀ *ᵥ u))) 0 0
  rw [H_at_zero_vec] at t1
  have t2 := h2 (-(pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ (y + Kᵀ *ᵥ u))))) (y + Kᵀ *ᵥ u)
  rw [← H_min' Γ Θ F hΓ] at t2
  have t3 := h1 (-(pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ (-(Kᵀ *ᵥ u)) + Umᵀ *ᵥ u)))) (-(Kᵀ *ᵥ u)) u
  rw [← H_min' Γ Θ F hΓ] at t3
  have t4 := hP.posSemidef.dotProduct_mulVec_nonneg (t + Kᵀ *ᵥ u)
  rw [star_real] at t4
  linarith

/-- Core of Theorem 5.3(b): the strict version. -/
theorem core_b (hΓ : Γᵀ = Γ) (hF : Fᵀ = F) (hP : P.PosDef)
    (h1 : ∀ x y u, (x ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0) → 0 < H Γ Θ F x (Xmᵀ *ᵥ y + Umᵀ *ᵥ u))
    (h2 : ∀ x y, (x ≠ 0 ∨ y ≠ 0) → y ⬝ᵥ (P *ᵥ y) < H Γ Θ F x (Xmᵀ *ᵥ y)) :
    ∀ x y u t, (x ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0 ∨ t ≠ 0) →
      0 < form Γ Θ F Xm Um P (gainK Γ Θ F Xm Um * P) x y u t := by
  have h1w : ∀ x y u, 0 ≤ H Γ Θ F x (Xmᵀ *ᵥ y + Umᵀ *ᵥ u) := by
    intro x y u
    by_cases h : x ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0
    · exact (h1 x y u h).le
    · push Not at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [H]
  have h2w : ∀ x y, y ⬝ᵥ (P *ᵥ y) ≤ H Γ Θ F x (Xmᵀ *ᵥ y) := by
    intro x y
    by_cases h : x ≠ 0 ∨ y ≠ 0
    · exact (h2 x y h).le
    · push Not at h
      obtain ⟨rfl, rfl⟩ := h
      simp [H]
  intro x y u t hne
  have hPs : Pᵀ = P := by
    have := hP.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hr := range_of_nonneg Γ Θ F hΓ (Xmᵀ *ᵥ y + Umᵀ *ᵥ u) (fun x' => h1w x' y u)
  rw [form_decomp Γ Θ F Xm Um P hΓ hF hPs _ (gainK_spec Γ Θ F Xm Um P hΓ hP h2w) x y u t hr]
  set K := gainK Γ Θ F Xm Um
  have t1 := h1w (x + pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ y + Umᵀ *ᵥ u))) 0 0
  rw [H_at_zero_vec] at t1
  have t2 := h2w (-(pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ (y + Kᵀ *ᵥ u))))) (y + Kᵀ *ᵥ u)
  rw [← H_min' Γ Θ F hΓ] at t2
  have t3 := h1w (-(pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ (-(Kᵀ *ᵥ u)) + Umᵀ *ᵥ u)))) (-(Kᵀ *ᵥ u)) u
  rw [← H_min' Γ Θ F hΓ] at t3
  have t4 := hP.posSemidef.dotProduct_mulVec_nonneg (t + Kᵀ *ᵥ u)
  rw [star_real] at t4
  by_contra hle
  push Not at hle
  -- every square vanishes; deduce all variables vanish
  have hu : u = 0 := by
    by_contra hu
    have s3 := h1 (-(pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ (-(Kᵀ *ᵥ u)) + Umᵀ *ᵥ u)))) (-(Kᵀ *ᵥ u)) u
      (Or.inr (Or.inr hu))
    rw [← H_min' Γ Θ F hΓ] at s3
    linarith
  subst hu
  have hy : y = 0 := by
    by_contra hy
    have s2 := h2 (-(pinv Γ *ᵥ (Θ *ᵥ (Xmᵀ *ᵥ (y + Kᵀ *ᵥ 0))))) (y + Kᵀ *ᵥ 0)
      (Or.inr (by simpa using hy))
    rw [← H_min' Γ Θ F hΓ] at s2
    linarith
  subst hy
  have ht : t = 0 := by
    by_contra ht
    have s4 := hP.dotProduct_mulVec_pos (x := t + Kᵀ *ᵥ 0) (by simpa using ht)
    rw [star_real] at s4
    linarith
  subst ht
  have hx : x = 0 := by
    by_contra hx
    have s1 := h1 x 0 0 (Or.inl hx)
    rw [H_at_zero_vec] at s1
    simp only [mulVec_zero, add_zero] at t1 t2 t3 t4 hle
    simp at hle t2 t3
    linarith
  subst hx
  simp at hne

end Main

end QMIRedAux

namespace QMIRedAux

section Concrete
open QuadMatIneq.Stabilization (Xplus Xminus)

set_option linter.unusedSectionVars false
variable {n m T : ℕ}

lemma symm_of_InPi {Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ} (hΦ : InPi Φ) : Φᵀ = Φ := by
  have := hΦ.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

lemma symm22 {Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ} (hΦ : Φᵀ = Φ) :
    (Φ.toBlocks₂₂)ᵀ = Φ.toBlocks₂₂ := by
  conv_rhs => rw [← hΦ]
  ext i j; rfl

lemma symm_of_posDef {κ : Type*} [Fintype κ] {P : Matrix κ κ ℝ} (hP : P.PosDef) : Pᵀ = P := by
  have := hP.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

lemma Gamma_symm {Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ} (hΦ : Φᵀ = Φ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = P) (β : ℝ) :
    (Gamma Φ X P β)ᵀ = Gamma Φ X P β := by
  simp [Gamma, transpose_sub, transpose_mul, hP, hΦ, Matrix.mul_assoc]

lemma Vt_mulVec (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (Um : Matrix (Fin m) (Fin T) ℝ)
    (y : Fin n → ℝ) (u : Fin m → ℝ) :
    (Vmat X Um)ᵀ *ᵥ Sum.elim y u = (Xminus X)ᵀ *ᵥ y + Umᵀ *ᵥ u := by
  rw [Vmat, transpose_fromRows, fromCols_mulVec_sumElim]

lemma sumElim_ne_zero {α β : Type*} {y : α → ℝ} {u : β → ℝ} :
    Sum.elim y u ≠ 0 ↔ y ≠ 0 ∨ u ≠ 0 := by
  constructor
  · intro h; by_contra h'; push Not at h'; obtain ⟨rfl, rfl⟩ := h'
    exact h (by ext (i | i) <;> rfl)
  · rintro (h | h) h0 <;> apply h <;> ext i
    · exact congrFun h0 (Sum.inl i)
    · exact congrFun h0 (Sum.inr i)

lemma eq_sumElim {α β : Type*} (w : α ⊕ β → ℝ) : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
  ext (i | i) <;> rfl

/-- `H` along the image of `Vᵀ`. -/
lemma H_V {ι τ κ : Type*} [Fintype ι] [Fintype τ] [Fintype κ] (Γ : Matrix ι ι ℝ)
    (Θ : Matrix ι τ ℝ) (F : Matrix τ τ ℝ) (V : Matrix κ τ ℝ) (x : ι → ℝ) (z : κ → ℝ) :
    H Γ Θ F x (Vᵀ *ᵥ z) = x ⬝ᵥ (Γ *ᵥ x) + 2 * (x ⬝ᵥ ((Θ * Vᵀ) *ᵥ z)) +
      z ⬝ᵥ ((V * (-F) * Vᵀ) *ᵥ z) := by
  rw [H, qf_mul_transpose, ← mulVec_mulVec, neg_mulVec, dotProduct_neg]
  ring

/-- the Schur-complement expression evaluated at the minimizer. -/
lemma schur_eval {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Γ : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (hS : Sᵀ = S) (x : ι → ℝ) :
    x ⬝ᵥ ((Γ - B * pinv S * Bᵀ) *ᵥ x) =
      x ⬝ᵥ (Γ *ᵥ x) + 2 * (x ⬝ᵥ (B *ᵥ (-(pinv S *ᵥ (Bᵀ *ᵥ x))))) +
        (-(pinv S *ᵥ (Bᵀ *ᵥ x))) ⬝ᵥ (S *ᵥ (-(pinv S *ᵥ (Bᵀ *ᵥ x)))) := by
  obtain ⟨-, h2, -, -⟩ := pinv_spec S
  have hG := pinv_symm hS
  have e1 : x ⬝ᵥ ((B * pinv S * Bᵀ) *ᵥ x) = (Bᵀ *ᵥ x) ⬝ᵥ (pinv S *ᵥ (Bᵀ *ᵥ x)) :=
    qf_mul_transpose B (pinv S) x
  have e2 : x ⬝ᵥ (B *ᵥ (pinv S *ᵥ (Bᵀ *ᵥ x))) = (Bᵀ *ᵥ x) ⬝ᵥ (pinv S *ᵥ (Bᵀ *ᵥ x)) :=
    dot_mulVec_transpose B x _
  have e3 : (pinv S *ᵥ (Bᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ (pinv S *ᵥ (Bᵀ *ᵥ x))) =
      (Bᵀ *ᵥ x) ⬝ᵥ (pinv S *ᵥ (Bᵀ *ᵥ x)) := by
    rw [mulVec_dot, hG, mulVec_mulVec, mulVec_mulVec, h2]
  simp only [sub_mulVec, dotProduct_sub, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    e1, e2, e3]
  ring

/-- the completed square for the Schur complement (generalized: needs the range condition). -/
lemma schur_complete {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Γ : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (hS : Sᵀ = S)
    (hr : S * pinv S * Bᵀ = Bᵀ) (x : ι → ℝ) (z : κ → ℝ) :
    x ⬝ᵥ (Γ *ᵥ x) + 2 * (x ⬝ᵥ (B *ᵥ z)) + z ⬝ᵥ (S *ᵥ z) =
      x ⬝ᵥ ((Γ - B * pinv S * Bᵀ) *ᵥ x) +
        (z + pinv S *ᵥ (Bᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ (z + pinv S *ᵥ (Bᵀ *ᵥ x))) := by
  have hSw : S *ᵥ (pinv S *ᵥ (Bᵀ *ᵥ x)) = Bᵀ *ᵥ x := by
    rw [mulVec_mulVec, mulVec_mulVec, hr]
  have e1 : x ⬝ᵥ ((B * pinv S * Bᵀ) *ᵥ x) = (Bᵀ *ᵥ x) ⬝ᵥ (pinv S *ᵥ (Bᵀ *ᵥ x)) :=
    qf_mul_transpose B (pinv S) x
  have c1 := comm_of_symm S hS z (pinv S *ᵥ (Bᵀ *ᵥ x))
  have e2 : z ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ (B *ᵥ z) := by
    rw [dot_mulVec_transpose, transpose_transpose, dotProduct_comm]
  have e3 : (pinv S *ᵥ (Bᵀ *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ x) = (Bᵀ *ᵥ x) ⬝ᵥ (pinv S *ᵥ (Bᵀ *ᵥ x)) :=
    dotProduct_comm _ _
  simp only [sub_mulVec, dotProduct_sub, mulVec_add, dotProduct_add, add_dotProduct, hSw, e1,
    e2, e3] at c1 ⊢
  linarith

/-- the range condition from a kernel inclusion. -/
lemma range_of_ker {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (hS : Sᵀ = S)
    (hker : ∀ z, S *ᵥ z = 0 → B *ᵥ z = 0) : S * pinv S * Bᵀ = Bᵀ := by
  obtain ⟨h1, -, h3, -⟩ := pinv_spec S
  set Q := 1 - S * pinv S with hQ
  have hQs : Qᵀ = Q := by rw [hQ, transpose_sub, transpose_one, h3]
  have hQS : Q * S = 0 := by rw [hQ, Matrix.sub_mul, Matrix.one_mul, h1, sub_self]
  have hSQ : S * Q = 0 := by
    have := congrArg transpose hQS
    rwa [transpose_mul, hS, hQs, transpose_zero] at this
  have hBQ : B * Q = 0 := by
    ext i j
    have hz : S *ᵥ (fun k => Q k j) = 0 := by
      ext k; exact congrFun (congrFun hSQ k) j
    exact congrFun (hker _ hz) i
  have : Qᵀ * Bᵀ = 0 := by rw [← transpose_mul, hBQ, transpose_zero]
  rw [hQs, hQ, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
  exact this.symm

end Concrete

end QMIRedAux

namespace QMIRedAux

section Thm
open QuadMatIneq.Stabilization (Xplus Xminus)

set_option linter.unusedSectionVars false
variable {n m T : ℕ} (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ)
  (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (Um : Matrix (Fin m) (Fin T) ℝ)

/-- `S = [X₋;U₋](−Φ₂₂)[X₋;U₋]ᵀ`. -/
noncomputable abbrev Smat : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Vmat X Um * (-Φ.toBlocks₂₂) * (Vmat X Um)ᵀ

/-- `B = Θ[X₋;U₋]ᵀ`. -/
noncomputable abbrev Bmat : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ := Theta Φ X * (Vmat X Um)ᵀ

lemma isHermitian_of_symm {κ : Type*} {M : Matrix κ κ ℝ} (h : Mᵀ = M) : M.IsHermitian := by
  unfold IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]; exact h

lemma Smat_symm (hΦ : Φᵀ = Φ) : (Smat Φ X Um)ᵀ = Smat Φ X Um := by
  simp [Smat, transpose_mul, symm22 hΦ, Matrix.mul_assoc]

lemma lmi59a_eq (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    lmi59a Φ X Um P β = Gamma Φ X P β - Bmat Φ X Um * pinv (Smat Φ X Um) * (Bmat Φ X Um)ᵀ := by
  have e : Vmat X Um * Φ.toBlocks₂₂ * (Vmat X Um)ᵀ = -(Smat Φ X Um) := by
    simp [Smat, Matrix.mul_neg, Matrix.neg_mul]
  rw [lmi59a, e, pinv_neg]
  simp [Bmat, transpose_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]

lemma ker_cond (hΦ : InPi Φ) : ∀ z, Smat Φ X Um *ᵥ z = 0 → Bmat Φ X Um *ᵥ z = 0 := by
  intro z hz
  have hq : (Vmat X Um)ᵀ *ᵥ z ⬝ᵥ ((-Φ.toBlocks₂₂) *ᵥ ((Vmat X Um)ᵀ *ᵥ z)) = 0 := by
    rw [← qf_mul_transpose, hz, dotProduct_zero]
  have h0 := (hΦ.2.1.dotProduct_mulVec_zero_iff ((Vmat X Um)ᵀ *ᵥ z)).mp (by rw [star_real]; exact hq)
  have h22 : Φ.toBlocks₂₂ *ᵥ ((Vmat X Um)ᵀ *ᵥ z) = 0 := by
    rw [neg_mulVec] at h0; exact neg_eq_zero.mp h0
  have h12 := hΦ.2.2.2 _ h22
  rw [Bmat, ← mulVec_mulVec, Theta, add_mulVec, h12, ← mulVec_mulVec, h22, mulVec_zero, add_zero]

lemma Smat_nonneg (hΦ : InPi Φ) (z : Fin n ⊕ Fin m → ℝ) : 0 ≤ z ⬝ᵥ (Smat Φ X Um *ᵥ z) := by
  rw [qf_mul_transpose]
  have := hΦ.2.1.dotProduct_mulVec_nonneg ((Vmat X Um)ᵀ *ᵥ z)
  rwa [star_real] at this

lemma sandwich_symm {κ ρ : Type*} [Fintype κ] [Fintype ρ] (B : Matrix κ ρ ℝ) (G : Matrix ρ ρ ℝ)
    (hG : Gᵀ = G) : (B * G * Bᵀ)ᵀ = B * G * Bᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hG, Matrix.mul_assoc]

lemma lmi59a_symm (hΦ : Φᵀ = Φ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = P) (β : ℝ) :
    (lmi59a Φ X Um P β)ᵀ = lmi59a Φ X Um P β := by
  rw [lmi59a_eq, transpose_sub, Gamma_symm hΦ X hP,
    sandwich_symm _ _ (pinv_symm (Smat_symm Φ X Um hΦ))]

lemma lmi59b_symm (hΦ : Φᵀ = Φ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = P) (β : ℝ) :
    (lmi59b Φ X P β)ᵀ = lmi59b Φ X P β := by
  simp [lmi59b, transpose_sub, fromBlocks_transpose, hP, transpose_mul, hΦ, Matrix.mul_assoc]

lemma lmi55_symm (hΦ : Φᵀ = Φ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = P)
    (L : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) :
    (lmi55 Φ X Um P L β)ᵀ = lmi55 Φ X Um P L β := by
  simp [lmi55, blk55, transpose_sub, fromBlocks_transpose, hP, transpose_mul, hΦ, Matrix.mul_assoc]

lemma split4 (w : (Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin n) → ℝ) :
    ∃ x y u t, w = Sum.elim (Sum.elim x y) (Sum.elim u t) :=
  ⟨_, _, _, _, by ext ((i | i) | (i | i)) <;> rfl⟩

lemma split2 {α β : Type*} (w : α ⊕ β → ℝ) : ∃ x y, w = Sum.elim x y :=
  ⟨_, _, by ext (i | i) <;> rfl⟩

lemma ne4 {x y : Fin n → ℝ} {u : Fin m → ℝ} {t : Fin n → ℝ}
    (h : Sum.elim (Sum.elim x y) (Sum.elim u t) ≠ 0) : x ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0 ∨ t ≠ 0 := by
  rcases sumElim_ne_zero.mp h with h | h <;> rcases sumElim_ne_zero.mp h with h | h <;> tauto

/-! ### the hypotheses `h1`, `h2` of the core lemmas -/

lemma h1_of_59a (hΦ : InPi Φ) (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (h : (lmi59a Φ X Um P β).PosSemidef) :
    ∀ x y u, 0 ≤ H (Gamma Φ X P β) (Theta Φ X) Φ.toBlocks₂₂ x ((Xminus X)ᵀ *ᵥ y + Umᵀ *ᵥ u) := by
  intro x y u
  have hS := Smat_symm Φ X Um (symm_of_InPi hΦ)
  rw [← Vt_mulVec, H_V, schur_complete _ _ _ hS (range_of_ker _ _ hS (ker_cond Φ X Um hΦ)),
    ← lmi59a_eq]
  have a := h.dotProduct_mulVec_nonneg x
  rw [star_real] at a
  have b := Smat_nonneg Φ X Um hΦ (Sum.elim y u + pinv (Smat Φ X Um) *ᵥ ((Bmat Φ X Um)ᵀ *ᵥ x))
  linarith

lemma h2_of_59b (hΦ : InPi Φ) (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (h : (lmi59b Φ X P β).PosSemidef) :
    ∀ x y, y ⬝ᵥ (P *ᵥ y) ≤ H (Gamma Φ X P β) (Theta Φ X) Φ.toBlocks₂₂ x ((Xminus X)ᵀ *ᵥ y) := by
  intro x y
  have a := h.dotProduct_mulVec_nonneg (Sum.elim x y)
  rw [star_real, form59b Φ (symm_of_InPi hΦ)] at a
  linarith

lemma h1_of_55 (hΦ : InPi Φ) (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ)
    (β : ℝ) (h : (lmi55 Φ X Um P L β).PosSemidef) :
    ∀ x y u, 0 ≤ H (Gamma Φ X P β) (Theta Φ X) Φ.toBlocks₂₂ x ((Xminus X)ᵀ *ᵥ y + Umᵀ *ᵥ u) := by
  intro x y u
  have a := h.dotProduct_mulVec_nonneg (Sum.elim (Sum.elim x y) (Sum.elim u y))
  rw [star_real, form55 Φ (symm_of_InPi hΦ)] at a
  linarith

lemma h59b_of_55 (hΦ : InPi Φ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (L : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) (h : (lmi55 Φ X Um P L β).PosSemidef) :
    (lmi59b Φ X P β).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_symm (lmi59b_symm Φ X (symm_of_InPi hΦ) hP β)) (fun w => ?_)
  obtain ⟨x, y, rfl⟩ := split2 w
  have a := h.dotProduct_mulVec_nonneg (Sum.elim (Sum.elim x y) (Sum.elim 0 0))
  rw [star_real, form55 Φ (symm_of_InPi hΦ)] at a
  rw [star_real, form59b Φ (symm_of_InPi hΦ)]
  simpa using a

lemma h59a_of_h1 (hΦ : InPi Φ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (β : ℝ)
    (h1 : ∀ x y u,
      0 ≤ H (Gamma Φ X P β) (Theta Φ X) Φ.toBlocks₂₂ x ((Xminus X)ᵀ *ᵥ y + Umᵀ *ᵥ u)) :
    (lmi59a Φ X Um P β).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_symm (lmi59a_symm Φ X Um (symm_of_InPi hΦ) hP β)) (fun x => ?_)
  have hS := Smat_symm Φ X Um (symm_of_InPi hΦ)
  rw [star_real, lmi59a_eq, schur_eval _ _ _ hS]
  obtain ⟨y, u, hz⟩ := split2 (-(pinv (Smat Φ X Um) *ᵥ ((Bmat Φ X Um)ᵀ *ᵥ x)))
  rw [hz]
  have := h1 x y u
  rwa [← Vt_mulVec, H_V] at this

/-! ### the four children -/

theorem child_a_iff (hΦ : InPi Φ) (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (hP : P.PosDef) :
    (∃ L : Matrix (Fin m) (Fin n) ℝ, (lmi55 Φ X Um P L β).PosSemidef) ↔
      (lmi59a Φ X Um P β).PosSemidef ∧ (lmi59b Φ X P β).PosSemidef := by
  have hPs := symm_of_posDef hP
  have hΦs := symm_of_InPi hΦ
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨h59a_of_h1 Φ X Um hΦ P hPs β (h1_of_55 Φ X Um hΦ P L β hL),
      h59b_of_55 Φ X Um hΦ P hPs L β hL⟩
  · rintro ⟨ha, hb⟩
    refine ⟨gainK (Gamma Φ X P β) (Theta Φ X) Φ.toBlocks₂₂ (Xminus X) Um * P, ?_⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_of_symm (lmi55_symm Φ X Um hΦs hPs _ β)) (fun w => ?_)
    obtain ⟨x, y, u, t, rfl⟩ := split4 w
    rw [star_real, form55 Φ hΦs]
    exact core_a _ _ _ _ _ _ (Gamma_symm hΦs X hPs β) (symm22 hΦs) hP
      (h1_of_59a Φ X Um hΦ P β ha) (h2_of_59b Φ X hΦ P β hb) x y u t

theorem child_a_gain (hΦ : InPi Φ) (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (hP : P.PosDef)
    (ha : (lmi59a Φ X Um P β).PosSemidef) (hb : (lmi59b Φ X P β).PosSemidef) :
    (lmi55 Φ X Um P (gain510 Φ X Um (Gamma Φ X P β) * P) β).PosSemidef := by
  have hPs := symm_of_posDef hP
  have hΦs := symm_of_InPi hΦ
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_symm (lmi55_symm Φ X Um hΦs hPs _ β)) (fun w => ?_)
  obtain ⟨x, y, u, t, rfl⟩ := split4 w
  rw [star_real, form55 Φ hΦs]
  exact core_a _ _ _ _ _ _ (Gamma_symm hΦs X hPs β) (symm22 hΦs) hP
    (h1_of_59a Φ X Um hΦ P β ha) (h2_of_59b Φ X hΦ P β hb) x y u t

end Thm

end QMIRedAux

namespace QMIRedAux

section ThmB
open QuadMatIneq.Stabilization (Xplus Xminus)

set_option linter.unusedSectionVars false
variable {n m T : ℕ} (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ)
  (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (Um : Matrix (Fin m) (Fin T) ℝ)

lemma lmi56_eq (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ) :
    QuadMatIneq.Stabilization.lmi56 Φ X Um P L = lmi55 Φ X Um P L 0 := by
  simp only [lmi55, blk55, zero_smul, sub_zero]
  rfl

lemma lmi511b_eq (P : Matrix (Fin n) (Fin n) ℝ) : lmi511b Φ X P = lmi59b Φ X P 0 := by
  simp only [lmi59b, zero_smul, sub_zero]
  rfl

lemma GammaB_eq (P : Matrix (Fin n) (Fin n) ℝ) : GammaB Φ X P = Gamma Φ X P 0 := by
  simp only [Gamma, zero_smul, sub_zero]
  rfl

lemma full_row_rank_injective {ι σ : Type*} [Fintype ι] [Fintype σ]
    (B : Matrix σ ι ℝ) (hB : B.rank = Fintype.card ι) :
    Function.Injective (fun v => B *ᵥ v) := by
  have hdim := B.mulVecLin.finrank_range_add_finrank_ker
  have hr : Module.finrank ℝ (LinearMap.range B.mulVecLin) = Fintype.card ι := hB
  rw [hr, Module.finrank_pi] at hdim
  have hz : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 0 := by omega
  have hk : LinearMap.ker B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hz
  exact LinearMap.ker_eq_bot.mp hk

lemma Smat_posDef (hΦ : InPi Φ) (hR : (-Φ.toBlocks₂₂).PosDef)
    (hrank : (Matrix.fromRows (Xminus X) Um).rank = n + m) : (Smat Φ X Um).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_symm (Smat_symm Φ X Um (symm_of_InPi hΦ))) (fun z hz => ?_)
  have hinj := full_row_rank_injective ((Vmat X Um)ᵀ) (by
    rw [rank_transpose]; simpa [Vmat] using hrank)
  have hVz : (Vmat X Um)ᵀ *ᵥ z ≠ 0 := by
    intro h0; apply hz; apply hinj; simp only [mulVec_zero]; exact h0
  rw [star_real, qf_mul_transpose]
  have := hR.dotProduct_mulVec_pos hVz
  rwa [star_real] at this

lemma lmi511a_eq (hΦ : InPi Φ) (hR : (-Φ.toBlocks₂₂).PosDef)
    (hrank : (Matrix.fromRows (Xminus X) Um).rank = n + m) (P : Matrix (Fin n) (Fin n) ℝ) :
    lmi511a Φ X Um P = lmi59a Φ X Um P 0 := by
  have hU : IsUnit (Smat Φ X Um) := (Smat_posDef Φ X Um hΦ hR hrank).isUnit
  have e : Vmat X Um * Φ.toBlocks₂₂ * (Vmat X Um)ᵀ = -(Smat Φ X Um) := by
    simp [Smat, Matrix.mul_neg, Matrix.neg_mul]
  have hU' : IsUnit (Vmat X Um * Φ.toBlocks₂₂ * (Vmat X Um)ᵀ) := by rw [e]; exact hU.neg
  rw [lmi511a, lmi59a, ← pinv_eq_inv hU', GammaB_eq]

/-! strict hypotheses -/

lemma h1s_of_59a (hΦ : InPi Φ) (hR : (-Φ.toBlocks₂₂).PosDef)
    (hrank : (Matrix.fromRows (Xminus X) Um).rank = n + m) (P : Matrix (Fin n) (Fin n) ℝ)
    (h : (lmi59a Φ X Um P 0).PosDef) :
    ∀ x y u, (x ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0) →
      0 < H (Gamma Φ X P 0) (Theta Φ X) Φ.toBlocks₂₂ x ((Xminus X)ᵀ *ᵥ y + Umᵀ *ᵥ u) := by
  intro x y u hne
  have hS := Smat_symm Φ X Um (symm_of_InPi hΦ)
  have hSpd := Smat_posDef Φ X Um hΦ hR hrank
  rw [← Vt_mulVec, H_V, schur_complete _ _ _ hS (range_of_ker _ _ hS (ker_cond Φ X Um hΦ)),
    ← lmi59a_eq]
  have b := Smat_nonneg Φ X Um hΦ (Sum.elim y u + pinv (Smat Φ X Um) *ᵥ ((Bmat Φ X Um)ᵀ *ᵥ x))
  by_cases hx : x = 0
  · subst hx
    have hz : Sum.elim y u ≠ 0 := sumElim_ne_zero.mpr (by tauto)
    have := hSpd.dotProduct_mulVec_pos hz
    rw [star_real] at this
    simpa using this
  · have a := h.dotProduct_mulVec_pos hx
    rw [star_real] at a
    linarith

lemma h2s_of_59b (hΦ : InPi Φ) (P : Matrix (Fin n) (Fin n) ℝ)
    (h : (lmi59b Φ X P 0).PosDef) :
    ∀ x y, (x ≠ 0 ∨ y ≠ 0) →
      y ⬝ᵥ (P *ᵥ y) < H (Gamma Φ X P 0) (Theta Φ X) Φ.toBlocks₂₂ x ((Xminus X)ᵀ *ᵥ y) := by
  intro x y hne
  have a := h.dotProduct_mulVec_pos (sumElim_ne_zero.mpr hne)
  rw [star_real, form59b Φ (symm_of_InPi hΦ)] at a
  linarith

lemma h1s_of_55 (hΦ : InPi Φ) (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ)
    (h : (lmi55 Φ X Um P L 0).PosDef) :
    ∀ x y u, (x ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0) →
      0 < H (Gamma Φ X P 0) (Theta Φ X) Φ.toBlocks₂₂ x ((Xminus X)ᵀ *ᵥ y + Umᵀ *ᵥ u) := by
  intro x y u hne
  have hw : Sum.elim (Sum.elim x y) (Sum.elim u y) ≠ 0 :=
    sumElim_ne_zero.mpr (by
      rcases hne with h | h | h
      · exact Or.inl (sumElim_ne_zero.mpr (Or.inl h))
      · exact Or.inl (sumElim_ne_zero.mpr (Or.inr h))
      · exact Or.inr (sumElim_ne_zero.mpr (Or.inl h)))
  have a := h.dotProduct_mulVec_pos hw
  rw [star_real, form55 Φ (symm_of_InPi hΦ)] at a
  linarith

lemma h59bs_of_55 (hΦ : InPi Φ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (L : Matrix (Fin m) (Fin n) ℝ) (h : (lmi55 Φ X Um P L 0).PosDef) :
    (lmi59b Φ X P 0).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_symm (lmi59b_symm Φ X (symm_of_InPi hΦ) hP 0)) (fun w hw => ?_)
  obtain ⟨x, y, rfl⟩ := split2 w
  have hw' : Sum.elim (Sum.elim x y) (Sum.elim (0 : Fin m → ℝ) (0 : Fin n → ℝ)) ≠ 0 :=
    sumElim_ne_zero.mpr (Or.inl hw)
  have a := h.dotProduct_mulVec_pos hw'
  rw [star_real, form55 Φ (symm_of_InPi hΦ)] at a
  rw [star_real, form59b Φ (symm_of_InPi hΦ)]
  simpa using a

lemma h59as_of_h1 (hΦ : InPi Φ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (h1 : ∀ x y u, (x ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0) →
      0 < H (Gamma Φ X P 0) (Theta Φ X) Φ.toBlocks₂₂ x ((Xminus X)ᵀ *ᵥ y + Umᵀ *ᵥ u)) :
    (lmi59a Φ X Um P 0).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_symm (lmi59a_symm Φ X Um (symm_of_InPi hΦ) hP 0)) (fun x hx => ?_)
  have hS := Smat_symm Φ X Um (symm_of_InPi hΦ)
  rw [star_real, lmi59a_eq, schur_eval _ _ _ hS]
  obtain ⟨y, u, hz⟩ := split2 (-(pinv (Smat Φ X Um) *ᵥ ((Bmat Φ X Um)ᵀ *ᵥ x)))
  rw [hz]
  have := h1 x y u (Or.inl hx)
  rwa [← Vt_mulVec, H_V] at this

/-! ### the strict children -/

theorem child_b_iff (hΦ : InPi Φ) (hR : (-Φ.toBlocks₂₂).PosDef)
    (hrank : (Matrix.fromRows (Xminus X) Um).rank = n + m)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) :
    (∃ L : Matrix (Fin m) (Fin n) ℝ, (QuadMatIneq.Stabilization.lmi56 Φ X Um P L).PosDef) ↔
      (lmi511a Φ X Um P).PosDef ∧ (lmi511b Φ X P).PosDef := by
  have hPs := symm_of_posDef hP
  have hΦs := symm_of_InPi hΦ
  rw [lmi511a_eq Φ X Um hΦ hR hrank, lmi511b_eq]
  simp only [lmi56_eq]
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨h59as_of_h1 Φ X Um hΦ P hPs (h1s_of_55 Φ X Um hΦ P L hL),
      h59bs_of_55 Φ X Um hΦ P hPs L hL⟩
  · rintro ⟨ha, hb⟩
    refine ⟨gainK (Gamma Φ X P 0) (Theta Φ X) Φ.toBlocks₂₂ (Xminus X) Um * P, ?_⟩
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_of_symm (lmi55_symm Φ X Um hΦs hPs _ 0)) (fun w hw => ?_)
    obtain ⟨x, y, u, t, rfl⟩ := split4 w
    rw [star_real, form55 Φ hΦs]
    exact core_b _ _ _ _ _ _ (Gamma_symm hΦs X hPs 0) (symm22 hΦs) hP
      (h1s_of_59a Φ X Um hΦ hR hrank P ha) (h2s_of_59b Φ X hΦ P hb) x y u t (ne4 hw)

theorem child_b_gain (hΦ : InPi Φ) (hR : (-Φ.toBlocks₂₂).PosDef)
    (hrank : (Matrix.fromRows (Xminus X) Um).rank = n + m)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (ha : (lmi511a Φ X Um P).PosDef) (hb : (lmi511b Φ X P).PosDef) :
    (QuadMatIneq.Stabilization.lmi56 Φ X Um P (gain510 Φ X Um (GammaB Φ X P) * P)).PosDef := by
  have hPs := symm_of_posDef hP
  have hΦs := symm_of_InPi hΦ
  rw [lmi511a_eq Φ X Um hΦ hR hrank] at ha
  rw [lmi511b_eq] at hb
  rw [lmi56_eq, GammaB_eq]
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_symm (lmi55_symm Φ X Um hΦs hPs _ 0)) (fun w hw => ?_)
  obtain ⟨x, y, u, t, rfl⟩ := split4 w
  rw [star_real, form55 Φ hΦs]
  exact core_b _ _ _ _ _ _ (Gamma_symm hΦs X hPs 0) (symm22 hΦs) hP
    (h1s_of_59a Φ X Um hΦ hR hrank P ha) (h2s_of_59b Φ X hΦ P hb) x y u t (ne4 hw)

end ThmB

end QMIRedAux

open QuadMatIneq.Reduced

theorem solution {n m T : ℕ} (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (Um : Matrix (Fin m) (Fin T) ℝ) (hΦ : InPi Φ)
    (hR : (-Φ.toBlocks₂₂).PosDef)
    (hrank : (Matrix.fromRows (QuadMatIneq.Stabilization.Xminus X) Um).rank = n + m)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (ha : (lmi511a Φ X Um P).PosDef) (hb : (lmi511b Φ X P).PosDef) :
    (QuadMatIneq.Stabilization.lmi56 Φ X Um P (gain510 Φ X Um (GammaB Φ X P) * P)).PosDef :=
  QMIRedAux.child_b_gain Φ X Um hΦ hR hrank P hP ha hb
