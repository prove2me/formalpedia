-- Prove2me | solution 1 for GoldfarbIdnani.DualQP.properties_2_6_to_2_9
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:03:16.115176+00:00
-- url     : https://prove2.me/submissions/69a6bc25-94f3-49a4-a5f9-82dcbbfa6fa0

import Mathlib
import Definitions.hex_fc.hex_87.Def_GoldfarbIdnani_DualQP_QP
set_option autoImplicit false
namespace GoldfarbIdnani.DualQP

open Matrix

lemma pd_nonneg {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (G *ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  · simpa using (hG.dotProduct_mulVec_pos hx).le

lemma pd_eq_zero {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (x : Fin n → ℝ)
    (h : x ⬝ᵥ (G *ᵥ x) ≤ 0) : x = 0 := by
  by_contra hx
  have := hG.dotProduct_mulVec_pos hx
  simp at this
  linarith

lemma Nmat_mulVec {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) (v : A → ℝ) :
    Nmat C A *ᵥ v = ∑ j, v j • normal C j := by
  ext k
  simp [mulVec, dotProduct, Nmat, normal, Finset.sum_apply, mul_comm]

lemma Nmat_inj {n m : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} {A : Finset (Fin m)} (hA : LinIndep C A) :
    Function.Injective (Nmat C A).mulVec := by
  intro v w h
  have h' : Nmat C A *ᵥ v = Nmat C A *ᵥ w := h
  have h1 : Nmat C A *ᵥ (v - w) = 0 := by rw [mulVec_sub, h']; simp
  rw [Nmat_mulVec] at h1
  have := Fintype.linearIndependent_iff.mp hA (v - w) h1
  funext i
  have := this i
  simpa [sub_eq_zero] using this

lemma M_posdef {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) :
    ((Nmat C A)ᵀ * G⁻¹ * Nmat C A).PosDef := by
  have := hG.inv.conjTranspose_mul_mul_same (Nmat_inj hA)
  simpa [conjTranspose_eq_transpose_of_trivial] using this

lemma H_eq {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (A : Finset (Fin m)) (g : Fin n → ℝ) :
    Hmat G C A *ᵥ g = G⁻¹ *ᵥ (g - Nmat C A *ᵥ (Nstar G C A *ᵥ g)) := by
  simp only [Hmat, Nstar, Matrix.sub_mulVec, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]

lemma NtH {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) (g : Fin n → ℝ) :
    (Nmat C A)ᵀ *ᵥ (Hmat G C A *ᵥ g) = 0 := by
  have hMu : IsUnit ((Nmat C A)ᵀ * G⁻¹ * Nmat C A) := (M_posdef hG hA).isUnit
  have hMM : ((Nmat C A)ᵀ * G⁻¹ * Nmat C A) * ((Nmat C A)ᵀ * G⁻¹ * Nmat C A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMu)
  have key : (Nmat C A)ᵀ * G⁻¹ * Nmat C A * Nstar G C A = (Nmat C A)ᵀ * G⁻¹ := by
    simp only [Nstar]
    calc _ = ((Nmat C A)ᵀ * G⁻¹ * Nmat C A * ((Nmat C A)ᵀ * G⁻¹ * Nmat C A)⁻¹) *
          ((Nmat C A)ᵀ * G⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMM, Matrix.one_mul]
  rw [H_eq, mulVec_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, key]
  simp

lemma GH {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (C : Matrix (Fin n) (Fin m) ℝ)
    (A : Finset (Fin m)) (g : Fin n → ℝ) :
    G *ᵥ (Hmat G C A *ᵥ g) = g - Nmat C A *ᵥ (Nstar G C A *ᵥ g) := by
  rw [H_eq, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)]
  simp

lemma sym_dot {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (x y : Fin n → ℝ) :
    x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x) := by
  have hGT : Gᵀ = G := by
    have := hG.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec]
  conv_lhs => rw [← hGT, vecMul_transpose]
  rw [dotProduct_comm]

lemma f_add {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (a x d : Fin n → ℝ) :
    f a G (x + d) = f a G x + grad a G x ⬝ᵥ d + (1 / 2 : ℝ) * (d ⬝ᵥ (G *ᵥ d)) := by
  have := sym_dot hG x d
  simp only [f, grad, dotProduct_add, add_dotProduct, mulVec_add]
  linarith [this, dotProduct_comm (G *ᵥ x) d]

lemma slack_add {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x d : Fin n → ℝ)
    (i : Fin m) : slack C b (x + d) i = slack C b x i + normal C i ⬝ᵥ d := by
  simp [slack, dotProduct_add]; ring

lemma normal_dot {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) (i : A)
    (d : Fin n → ℝ) : normal C i ⬝ᵥ d = ((Nmat C A)ᵀ *ᵥ d) i := rfl

lemma Nu_dot {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) (u : A → ℝ)
    (d : Fin n → ℝ) : (Nmat C A *ᵥ u) ⬝ᵥ d = u ⬝ᵥ ((Nmat C A)ᵀ *ᵥ d) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

lemma Nstar_N {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) :
    Nstar G C A * Nmat C A = 1 := by
  have hMu : IsUnit ((Nmat C A)ᵀ * G⁻¹ * Nmat C A) := (M_posdef hG hA).isUnit
  have := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMu)
  simpa only [Nstar, Matrix.mul_assoc] using this

lemma H_N {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) (v : A → ℝ) :
    Hmat G C A *ᵥ (Nmat C A *ᵥ v) = 0 := by
  have h : Nstar G C A *ᵥ (Nmat C A *ᵥ v) = v := by
    rw [mulVec_mulVec, Nstar_N hG hA, one_mulVec]
  rw [H_eq, h, sub_self, mulVec_zero]

lemma ext_mv {n : ℕ} {α : Type*} {P Q : Matrix α (Fin n) ℝ} (h : ∀ v, P *ᵥ v = Q *ᵥ v) : P = Q := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

lemma H_symm {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) :
    (Hmat G C A)ᵀ = Hmat G C A := by
  have hGT : G⁻¹ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    have := hG.isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rw [this]
  have hM : ((Nmat C A)ᵀ * G⁻¹ * Nmat C A)ᵀ = (Nmat C A)ᵀ * G⁻¹ * Nmat C A := by
    have := (M_posdef hG hA).isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hMi : ((Nmat C A)ᵀ * G⁻¹ * Nmat C A)⁻¹ᵀ = ((Nmat C A)ᵀ * G⁻¹ * Nmat C A)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hM]
  simp only [Hmat, Matrix.transpose_sub, Matrix.transpose_mul, hGT, hMi, transpose_transpose]
  simp only [Matrix.mul_assoc]

theorem main {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m))
    (hG : G.PosDef) (hA : LinIndep C A) :
    (∀ w : Fin n → ℝ, Hmat G C A *ᵥ w = 0 ↔ ∃ α : A → ℝ, w = Nmat C A *ᵥ α) ∧
    (Hmat G C A).PosSemidef ∧
    Hmat G C A * G * Hmat G C A = Hmat G C A ∧
    Nstar G C A * G * Hmat G C A = 0 := by
  have h3 : Hmat G C A * G * Hmat G C A = Hmat G C A := by
    apply ext_mv
    intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, GH hG, mulVec_sub, H_N hG hA, sub_zero]
  refine ⟨?_, ?_, h3, ?_⟩
  · intro w
    constructor
    · intro h
      refine ⟨Nstar G C A *ᵥ w, ?_⟩
      have := GH hG C A w
      rw [h, mulVec_zero] at this
      exact (sub_eq_zero.mp this.symm)
    · rintro ⟨α, rfl⟩
      exact H_N hG hA α
  · refine ⟨?_, ?_⟩
    · exact (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact H_symm hG hA)
    · intro x
      have hs := H_symm hG hA
      have : x ⬝ᵥ (Hmat G C A *ᵥ x) = (Hmat G C A *ᵥ x) ⬝ᵥ (G *ᵥ (Hmat G C A *ᵥ x)) := by
        conv_lhs => rw [← h3]
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hs]
      have h0 := pd_nonneg hG (Hmat G C A *ᵥ x)
      have e : (x.sum fun i xi => x.sum fun j xj => star xi * Hmat G C A i j * xj)
          = ⇑x ⬝ᵥ Hmat G C A *ᵥ ⇑x := by
        simp [Finsupp.sum_fintype, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
      rw [e, this]; exact h0
  · apply ext_mv
    intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, GH hG, mulVec_sub, mulVec_mulVec, Nstar_N hG hA,
      one_mulVec, sub_self, zero_mulVec]

end GoldfarbIdnani.DualQP

open Matrix
theorem solution {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m))
    (hG : G.PosDef) (hA : GoldfarbIdnani.DualQP.LinIndep C A) :
    (∀ w : Fin n → ℝ, GoldfarbIdnani.DualQP.Hmat G C A *ᵥ w = 0 ↔ ∃ α : A → ℝ, w = GoldfarbIdnani.DualQP.Nmat C A *ᵥ α) ∧
    (GoldfarbIdnani.DualQP.Hmat G C A).PosSemidef ∧
    GoldfarbIdnani.DualQP.Hmat G C A * G * GoldfarbIdnani.DualQP.Hmat G C A = GoldfarbIdnani.DualQP.Hmat G C A ∧
    GoldfarbIdnani.DualQP.Nstar G C A * G * GoldfarbIdnani.DualQP.Hmat G C A = 0 :=
  GoldfarbIdnani.DualQP.main G C A hG hA
