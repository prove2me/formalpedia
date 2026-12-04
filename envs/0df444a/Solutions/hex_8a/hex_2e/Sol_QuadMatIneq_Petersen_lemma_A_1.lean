-- Prove2me | solution 1 for QuadMatIneq.Petersen.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:03:35.589237+00:00
-- url     : https://prove2.me/submissions/7f3a2246-95f4-489c-b5fd-a2cf20593883

import Mathlib
import Definitions.hex_f9.hex_f4.Def_QuadMatIneq_Petersen_QMI

open Matrix

namespace PetersenAux

open QuadMatIneq.Petersen

lemma qt {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma inv_mid (a : ℝ) : a * a⁻¹ * a = a := by
  by_cases h : a = 0
  · simp [h]
  · field_simp

lemma inv_mid' (a : ℝ) : a⁻¹ * a * a⁻¹ = a⁻¹ := by
  by_cases h : a = 0
  · simp [h]
  · field_simp

lemma ginv_of_diag {n : Type*} [Fintype n] [DecidableEq n] (u : Matrix n n ℝ)
    (hu1 : uᵀ * u = 1) (d : n → ℝ) :
    let H := u * diagonal d * uᵀ
    let G := u * diagonal (fun i => (d i)⁻¹) * uᵀ
    H * G * H = H ∧ G * H * G = G ∧ Gᵀ = G ∧ H * G = G * H := by
  intro H G
  have e : ∀ a b : n → ℝ, (u * diagonal a * uᵀ) * (u * diagonal b * uᵀ) =
      u * diagonal (fun i => a i * b i) * uᵀ := by
    intro a b
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc uᵀ u, hu1, Matrix.one_mul, ← Matrix.mul_assoc (diagonal a),
      diagonal_mul_diagonal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [H, G]; rw [e, e]; simp_rw [inv_mid]
  · simp only [H, G]; rw [e, e]; simp_rw [inv_mid']
  · simp only [G]
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  · simp only [H, G]; rw [e, e]; simp_rw [mul_comm]

/-- A symmetric generalized inverse of a real symmetric matrix, from the spectral theorem. -/
lemma exists_sym_ginv {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (hH : H.IsHermitian) :
    ∃ G : Matrix n n ℝ, H * G * H = H ∧ G * H * G = G ∧ Gᵀ = G ∧ H * G = G * H := by
  set u : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ)
  have hst : star u = uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hu1 : uᵀ * u = 1 := by rw [← hst]; exact Unitary.coe_star_mul_self _
  have hspec : H = u * diagonal hH.eigenvalues * uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← hst]
    simpa using this
  obtain h := ginv_of_diag u hu1 hH.eigenvalues
  rw [← hspec] at h
  exact ⟨_, h⟩

lemma dself_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa using dotProduct_star_self_nonneg v

lemma pinv_spec {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) : IsMoorePenrose B (pinv B) := by
  obtain ⟨G, h1, h2, h3, h4⟩ := exists_sym_ginv (Bᵀ * B)
    (by simpa using isHermitian_conjTranspose_mul_self B)
  apply Classical.epsilon_spec (p := IsMoorePenrose B)
  simp only [Matrix.mul_assoc] at h1 h2 h4
  refine ⟨G * Bᵀ, ?_, ?_, ?_, ?_⟩
  · have hz : ∀ v, B *ᵥ ((1 - G * (Bᵀ * B)) *ᵥ v) = 0 := by
      intro v
      set w := (1 - G * (Bᵀ * B)) *ᵥ v
      have hw : (Bᵀ * B) *ᵥ w = 0 := by
        have : Bᵀ * B * (1 - G * (Bᵀ * B)) = 0 := by
          rw [Matrix.mul_sub, Matrix.mul_one]
          simp only [Matrix.mul_assoc]; rw [h1, sub_self]
        simp only [w, mulVec_mulVec, this, zero_mulVec]
      have : (B *ᵥ w) ⬝ᵥ (B *ᵥ w) = 0 := by rw [← qt, hw, dotProduct_zero]
      exact dotProduct_self_eq_zero.mp this
    have : B * (1 - G * (Bᵀ * B)) = 0 :=
      ext_iff_mulVec.mpr fun v => by rw [← mulVec_mulVec, hz v, zero_mulVec]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    simp only [Matrix.mul_assoc]
    exact this.symm
  · calc G * Bᵀ * B * (G * Bᵀ) = (G * (Bᵀ * (B * G))) * Bᵀ := by
          simp only [Matrix.mul_assoc]
      _ = G * Bᵀ := by rw [h2]
  · rw [transpose_mul, transpose_mul, transpose_transpose, h3, Matrix.mul_assoc]
  · rw [transpose_mul, transpose_mul, transpose_transpose, h3]; simp only [Matrix.mul_assoc]
    exact h4

lemma ker_of_psd {p q r : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (h : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ (B *ᵥ v) ⬝ᵥ (B *ᵥ v)) :
    A = (A * pinv B) * B := by
  obtain ⟨h1, -, -, -⟩ := pinv_spec B
  refine ext_iff_mulVec.mpr fun v => ?_
  have hb : B *ᵥ (v - (pinv B * B) *ᵥ v) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, h1, sub_self]
  have := h (v - (pinv B * B) *ᵥ v)
  rw [hb, dotProduct_zero] at this
  have hz := dotProduct_self_eq_zero.mp (le_antisymm this (dself_nonneg _))
  rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at hz
  rw [hz, Matrix.mul_assoc]

lemma proj_le {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (y : Fin p → ℝ) :
    (B *ᵥ (pinv B *ᵥ y)) ⬝ᵥ (B *ᵥ (pinv B *ᵥ y)) ≤ y ⬝ᵥ y := by
  obtain ⟨h1, -, h3, -⟩ := pinv_spec B
  set P := B * pinv B
  have hPP : P * P = P := by simp only [P]; rw [← Matrix.mul_assoc, h1]
  have hq : (B *ᵥ (pinv B *ᵥ y)) ⬝ᵥ (B *ᵥ (pinv B *ᵥ y)) = y ⬝ᵥ (P *ᵥ y) := by
    rw [mulVec_mulVec, ← qt, h3, hPP]
  have hr : ((1 - P) *ᵥ y) ⬝ᵥ ((1 - P) *ᵥ y) = y ⬝ᵥ y - y ⬝ᵥ (P *ᵥ y) := by
    rw [← qt, transpose_sub, transpose_one, h3]
    have : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP]; simp
    rw [this, sub_mulVec, one_mulVec, dotProduct_sub]
  rw [hq]
  have := dotProduct_self_star_nonneg ((1 - P) *ᵥ y)
  simp only [star_trivial] at this
  linarith

lemma qBA {p q r : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (x : Fin q → ℝ) :
    x ⬝ᵥ ((Bᵀ * B - Aᵀ * A) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) - (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [sub_mulVec, dotProduct_sub, qt, qt]

lemma qS {p r : ℕ} (S : Matrix (Fin r) (Fin p) ℝ) (y : Fin p → ℝ) :
    y ⬝ᵥ ((1 - Sᵀ * S) *ᵥ y) = y ⬝ᵥ y - (S *ᵥ y) ⬝ᵥ (S *ᵥ y) := by
  rw [sub_mulVec, dotProduct_sub, qt, one_mulVec]

lemma hermBA {p q r : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    (Bᵀ * B - Aᵀ * A).IsHermitian :=
  (by simpa using isHermitian_conjTranspose_mul_self B : (Bᵀ * B).IsHermitian).sub
    (by simpa using isHermitian_conjTranspose_mul_self A)

lemma hermS {p r : ℕ} (S : Matrix (Fin r) (Fin p) ℝ) : (1 - Sᵀ * S).IsHermitian :=
  isHermitian_one.sub (by simpa using isHermitian_conjTranspose_mul_self S)

lemma self_pos {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  simpa using (dotProduct_star_self_pos_iff (v := x)).2 hx

lemma inj_of_rank {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (h : B.rank = q) (v : Fin q → ℝ)
    (hv : B *ᵥ v = 0) : v = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  have h2 : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 0 := by
    unfold Matrix.rank at h; omega
  have h3 := Submodule.finrank_eq_zero.mp h2
  have : v ∈ LinearMap.ker B.mulVecLin := by simpa using hv
  rw [h3] at this
  simpa using this

end PetersenAux

open PetersenAux QuadMatIneq.Petersen in
theorem solution {p q r : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    ((Bᵀ * B - Aᵀ * A).PosSemidef ↔
        ∃ S : Matrix (Fin r) (Fin p) ℝ, A = S * B ∧ (1 - Sᵀ * S).PosSemidef) ∧
    (B.rank = q →
      ((Bᵀ * B - Aᵀ * A).PosDef ↔
        ∃ S : Matrix (Fin r) (Fin p) ℝ, A = S * B ∧ (1 - Sᵀ * S).PosDef)) ∧
    ((-(Aᵀ * A - Bᵀ * B)).PosSemidef →
      A = (A * pinv B) * B ∧ (1 - (A * pinv B)ᵀ * (A * pinv B)).PosSemidef) ∧
    ((-(Aᵀ * A - Bᵀ * B)).PosDef →
      A = (A * pinv B) * B ∧ (1 - (A * pinv B)ᵀ * (A * pinv B)).PosDef) := by
  have part3 : (Bᵀ * B - Aᵀ * A).PosSemidef →
      A = (A * pinv B) * B ∧ (1 - (A * pinv B)ᵀ * (A * pinv B)).PosSemidef := by
    intro h
    have hle : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := fun v => by
      have := h.dotProduct_mulVec_nonneg v
      rw [star_trivial, qBA] at this; linarith
    refine ⟨ker_of_psd A B hle, PosSemidef.of_dotProduct_mulVec_nonneg (hermS _) fun y => ?_⟩
    rw [star_trivial, qS, ← mulVec_mulVec]
    have := hle (pinv B *ᵥ y)
    have := proj_le B y
    linarith
  have part4 : (Bᵀ * B - Aᵀ * A).PosDef →
      A = (A * pinv B) * B ∧ (1 - (A * pinv B)ᵀ * (A * pinv B)).PosDef := by
    intro h
    have hle : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := fun v => by
      have := h.posSemidef.dotProduct_mulVec_nonneg v
      rw [star_trivial, qBA] at this; linarith
    refine ⟨ker_of_psd A B hle, PosDef.of_dotProduct_mulVec_pos (hermS _) fun y hy => ?_⟩
    rw [star_trivial, qS, ← mulVec_mulVec]
    by_cases hx : pinv B *ᵥ y = 0
    · rw [hx, mulVec_zero, dotProduct_zero]; linarith [self_pos hy]
    · have := h.dotProduct_mulVec_pos hx
      rw [star_trivial, qBA] at this
      have := proj_le B y
      linarith
  have neg_eq : -(Aᵀ * A - Bᵀ * B) = Bᵀ * B - Aᵀ * A := neg_sub _ _
  refine ⟨⟨fun h => ⟨_, (part3 h).1, (part3 h).2⟩, ?_⟩,
    fun hr => ⟨fun h => ⟨_, (part4 h).1, (part4 h).2⟩, ?_⟩,
    by rw [neg_eq]; exact part3, by rw [neg_eq]; exact part4⟩
  · rintro ⟨S, rfl, hS⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hermBA _ _) fun v => ?_
    rw [star_trivial, qBA, ← mulVec_mulVec]
    have := hS.dotProduct_mulVec_nonneg (B *ᵥ v)
    rw [star_trivial, qS] at this
    linarith
  · rintro ⟨S, rfl, hS⟩
    refine PosDef.of_dotProduct_mulVec_pos (hermBA _ _) fun v hv => ?_
    rw [star_trivial, qBA, ← mulVec_mulVec]
    have hBv : B *ᵥ v ≠ 0 := fun h0 => hv (inj_of_rank B hr v h0)
    have := hS.dotProduct_mulVec_pos hBv
    rw [star_trivial, qS] at this
    linarith
