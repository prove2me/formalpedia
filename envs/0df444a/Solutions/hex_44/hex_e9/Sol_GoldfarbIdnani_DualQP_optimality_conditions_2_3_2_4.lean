-- Prove2me | solution 1 for GoldfarbIdnani.DualQP.optimality_conditions_2_3_2_4
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T22:53:46.50282+00:00
-- url     : https://prove2.me/submissions/a8a0d73c-dc98-44ca-a4c1-bb75dff0597c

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

theorem main {n m : ℕ} (a : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (A : Finset (Fin m)) (xbar : Fin n → ℝ)
    (hG : G.PosDef) (hA : LinIndep C A) (hM : ∀ i ∈ A, slack C b xbar i = 0) :
    IsOptimalFor a G C b A xbar ↔
      ((∀ i ∈ A, 0 ≤ multVec G C A (grad a G xbar) i) ∧
        Hmat G C A *ᵥ grad a G xbar = 0) := by
  generalize hg : grad a G xbar = g
  set u := Nstar G C A *ᵥ g with hu
  have hfeas0 : FeasibleFor C b A xbar := fun i hi => by rw [hM i hi]
  have hgN : Hmat G C A *ᵥ g = 0 → g = Nmat C A *ᵥ u := by
    intro h
    have := GH hG C A g
    rw [h, mulVec_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have hmv : ∀ i (hi : i ∈ A), multVec G C A g i = u ⟨i, hi⟩ := by
    intro i hi; simp [multVec, hi, hu]
  constructor
  · rintro ⟨-, hopt⟩
    set w := Hmat G C A *ᵥ g with hw
    have hNw : (Nmat C A)ᵀ *ᵥ w = 0 := NtH hG hA g
    have hGw : G *ᵥ w = g - Nmat C A *ᵥ u := GH hG C A g
    have hgw : g ⬝ᵥ w = w ⬝ᵥ (G *ᵥ w) := by
      rw [hGw, dotProduct_sub, dotProduct_comm w (Nmat C A *ᵥ u), Nu_dot, hNw]
      simp [dotProduct_comm]
    have hw0 : w = 0 := by
      have hf : FeasibleFor C b A (xbar + -w) := by
        intro i hi
        rw [slack_add, hM i hi, normal_dot C A ⟨i, hi⟩, mulVec_neg, hNw]
        simp
      have h1 := hopt _ hf
      rw [f_add hG, hg, dotProduct_neg] at h1
      have h2 : (-w) ⬝ᵥ (G *ᵥ (-w)) = w ⬝ᵥ (G *ᵥ w) := by
        simp [mulVec_neg]
      rw [h2, hgw] at h1
      exact pd_eq_zero hG w (by linarith)
    refine ⟨?_, hw0⟩
    intro i hi
    by_contra hneg
    rw [hmv i hi] at hneg
    replace hneg := not_le.mp hneg
    set i0 : A := ⟨i, hi⟩
    have hg2 := hgN hw0
    obtain ⟨M, hMdef⟩ : ∃ M, M = (Nmat C A)ᵀ * G⁻¹ * Nmat C A := ⟨_, rfl⟩
    have hMu : IsUnit M := by rw [hMdef]; exact (M_posdef hG hA).isUnit
    have hMM : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMu)
    set e : A → ℝ := Pi.single i0 1 with he
    set d : Fin n → ℝ := G⁻¹ *ᵥ (Nmat C A *ᵥ (M⁻¹ *ᵥ e)) with hd
    have hNd : (Nmat C A)ᵀ *ᵥ d = e := by
      have : (Nmat C A)ᵀ *ᵥ d = (M * M⁻¹) *ᵥ e := by
        rw [hd]; simp only [mulVec_mulVec, hMdef, Matrix.mul_assoc]
      rw [this, hMM, one_mulVec]
    set c := d ⬝ᵥ (G *ᵥ d) with hc
    have hc0 : 0 ≤ c := pd_nonneg hG d
    have hgd : g ⬝ᵥ d = u i0 := by
      rw [hg2, Nu_dot, hNd, he]
      simp
    set t : ℝ := -(u i0) / (c + 1) with ht
    have htpos : 0 < t := by
      rw [ht]; apply div_pos <;> linarith
    have htc : t * (c + 1) = -(u i0) := by
      rw [ht]; field_simp
    have hf : FeasibleFor C b A (xbar + t • d) := by
      intro j hj
      rw [slack_add, hM j hj, normal_dot C A ⟨j, hj⟩, mulVec_smul, hNd]
      simp only [Pi.smul_apply, smul_eq_mul, zero_add, he, Pi.single_apply]
      split_ifs <;> simp [htpos.le]
    have h1 := hopt _ hf
    rw [f_add hG, hg] at h1
    simp only [smul_dotProduct, dotProduct_smul, mulVec_smul, smul_eq_mul, hgd] at h1
    rw [← hc] at h1
    have : t * t * c = t * (-(u i0) - t) := by nlinarith [htc]
    nlinarith [this]
  · rintro ⟨hu0, hH⟩
    refine ⟨hfeas0, fun y hy => ?_⟩
    have hg2 := hgN hH
    have hyx : y = xbar + (y - xbar) := by abel
    rw [hyx, f_add hG, hg]
    have h1 : 0 ≤ g ⬝ᵥ (y - xbar) := by
      rw [hg2, Nu_dot, dotProduct]
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg
      · rw [← hmv i.1 i.2]; exact hu0 i.1 i.2
      · rw [← normal_dot C A i]
        have := hy i.1 i.2
        have h3 := slack_add C b xbar (y - xbar) i.1
        rw [← hyx, hM i.1 i.2, zero_add] at h3
        linarith
    have h2 := pd_nonneg hG (y - xbar)
    linarith

end GoldfarbIdnani.DualQP

open Matrix
theorem solution {n m : ℕ} (a : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (A : Finset (Fin m)) (xbar : Fin n → ℝ)
    (hG : G.PosDef) (hA : GoldfarbIdnani.DualQP.LinIndep C A)
    (hM : ∀ i ∈ A, GoldfarbIdnani.DualQP.slack C b xbar i = 0) :
    GoldfarbIdnani.DualQP.IsOptimalFor a G C b A xbar ↔
      ((∀ i ∈ A, 0 ≤ GoldfarbIdnani.DualQP.multVec G C A (GoldfarbIdnani.DualQP.grad a G xbar) i) ∧
        GoldfarbIdnani.DualQP.Hmat G C A *ᵥ GoldfarbIdnani.DualQP.grad a G xbar = 0) :=
  GoldfarbIdnani.DualQP.main a G C b A xbar hG hA hM
