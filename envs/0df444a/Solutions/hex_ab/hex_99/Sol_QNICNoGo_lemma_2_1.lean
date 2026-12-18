-- Prove2me | solution 1 for QNICNoGo.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:22:29.323793+00:00
-- url     : https://prove2.me/submissions/70b98464-163c-42cb-9872-b212c4afdc7d

import Definitions.hex_1b.hex_fb.Def_QNICNoGo_Linear

set_option autoImplicit false

open scoped Matrix ComplexOrder

open QNICNoGo

namespace QNICAux39

open Matrix

lemma re_trace_mul_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  open scoped MatrixOrder in
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have h1 : (star C * C * B).trace = (C * B * Cᴴ).trace := by
    rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 := (hB.mul_mul_conjTranspose_same C).trace_nonneg
  rw [h1]
  exact (Complex.nonneg_iff.mp h2).1

/-- `Xᴴ Y X ⪰ 0` for `Y ⪰ 0`, written for a Hermitian `X`. -/
lemma herm_sandwich {ι : Type} [Fintype ι] {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (hY : Y.PosSemidef) : (X * Y * X).PosSemidef := by
  have := hY.conjTranspose_mul_mul_same X
  rwa [hX.eq] at this

end QNICAux39

open QNICAux39 Matrix

theorem solution {a : Type} [Fintype a] [DecidableEq a] (P₁ P₂ M ρ : Matrix a a ℂ)
    (hP₁ : IsProj P₁) (hP₂ : IsProj P₂) (hM : IsEffect M) (hcomm : M * P₁ = P₁ * M)
    (hρ : IsDensity ρ) (hρP₂ : P₂ * ρ * P₂ = ρ) :
    (M * P₁ * ρ * P₁).trace.re - (M * P₂ * P₁ * ρ * P₁ * P₂).trace.re ≤ 2 / (3 * Real.sqrt 3) := by
  obtain ⟨hP₁h, hP₁i⟩ := hP₁
  obtain ⟨hP₂h, hP₂i⟩ := hP₂
  obtain ⟨hM0, hM1⟩ := hM
  -- the scalar `c = 1/√3`
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set cR : ℝ := 1 / Real.sqrt 3 with hcR
  have hcR0 : 0 < cR := by positivity
  have hcR2 : 3 * cR ^ 2 = 1 := by
    rw [hcR, div_pow, hs2]; norm_num
  set c : ℂ := (cR : ℂ) with hcdef
  have hc : 3 * c ^ 2 = 1 := by
    rw [hcdef]; exact_mod_cast hcR2
  have hcstar : star c = c := by rw [hcdef]; exact Complex.conj_ofReal _
  -- the operators
  set A := P₂ * P₁ * P₂ with hA
  set B := P₂ * P₁ * M * P₁ * P₂ with hB
  set N := P₂ * M * P₂ with hN
  have hAh : A.IsHermitian := by
    simp only [hA, IsHermitian, conjTranspose_mul, hP₁h.eq, hP₂h.eq, Matrix.mul_assoc]
  -- positivity facts
  have hP₁c : (1 - P₁) * (1 - P₁) = 1 - P₁ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP₁i]; abel
  have hP₂c : (1 - P₂) * (1 - P₂) = 1 - P₂ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP₂i]; abel
  have hP₁ch : (1 - P₁)ᴴ = 1 - P₁ := by rw [conjTranspose_sub, conjTranspose_one, hP₁h.eq]
  have hP₂ch : (1 - P₂)ᴴ = 1 - P₂ := by rw [conjTranspose_sub, conjTranspose_one, hP₂h.eq]
  have hBpsd : B.PosSemidef := by
    have := hM0.conjTranspose_mul_mul_same (P₁ * P₂)
    simpa [conjTranspose_mul, hP₁h.eq, hP₂h.eq, hB, Matrix.mul_assoc] using this
  have hABpsd : (A - B).PosSemidef := by
    have := hM1.conjTranspose_mul_mul_same (P₁ * P₂)
    have e : (P₁ * P₂)ᴴ * (1 - M) * (P₁ * P₂) = A - B := by
      simp only [conjTranspose_mul, hP₁h.eq, hP₂h.eq, hA, hB, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₁ P₁ P₂, hP₁i]
    rwa [e] at this
  have hNBpsd : (N - B).PosSemidef := by
    have := hM0.conjTranspose_mul_mul_same ((1 - P₁) * P₂)
    have hMP : (1 - P₁) * M * (1 - P₁) = M - P₁ * M * P₁ := by
      have h1 : P₁ * M * P₁ = P₁ * M := by
        rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hP₁i]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      rw [h1, hcomm]
      abel
    have e : ((1 - P₁) * P₂)ᴴ * M * ((1 - P₁) * P₂) = N - B := by
      rw [conjTranspose_mul, hP₁ch, hP₂h.eq]
      have : P₂ * (1 - P₁) * M * ((1 - P₁) * P₂) = P₂ * ((1 - P₁) * M * (1 - P₁)) * P₂ := by
        simp only [Matrix.mul_assoc]
      rw [this, hMP]
      simp only [hN, hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rwa [e] at this
  have h1A : (1 - A).PosSemidef := by
    have e : 1 - A = (1 - P₂)ᴴ * (1 - P₂) + ((1 - P₁) * P₂)ᴴ * ((1 - P₁) * P₂) := by
      rw [hP₂ch, hP₂c, conjTranspose_mul, hP₁ch, hP₂h.eq]
      have : P₂ * (1 - P₁) * ((1 - P₁) * P₂) = P₂ * ((1 - P₁) * (1 - P₁)) * P₂ := by
        simp only [Matrix.mul_assoc]
      rw [this, hP₁c]
      simp only [hA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP₂i]
      abel
    rw [e]
    exact (posSemidef_conjTranspose_mul_self _).add (posSemidef_conjTranspose_mul_self _)
  -- Hermitian factors
  have hAc : (A - c • (1 : Matrix a a ℂ)).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_sub, hAh.eq, conjTranspose_smul, conjTranspose_one, hcstar]
  have h1cA : ((1 : Matrix a a ℂ) - c • A).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hAh.eq, hcstar]
  have hrA : ((4 * c) • (1 : Matrix a a ℂ) - A).PosSemidef := by
    have e : (4 * c) • (1 : Matrix a a ℂ) - A = ((4 * cR - 1 : ℝ) : ℂ) • 1 + (1 - A) := by
      rw [hcdef]; push_cast
      rw [sub_smul, one_smul]; abel
    rw [e]
    refine PosSemidef.add (PosSemidef.smul PosSemidef.one ?_) h1A
    have : 1 ≤ 4 * cR := by
      have hs3 : Real.sqrt 3 < 4 := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [hcR, mul_one_div, le_div_iff₀ hs]; linarith
    exact_mod_cast (show (0 : ℝ) ≤ 4 * cR - 1 by linarith)
  -- the key operator inequality `K - (B - ANA) ⪰ 0`
  have hQ : ((2 / 3 * c) • (1 : Matrix a a ℂ) - (B - A * N * A)).PosSemidef := by
    have e : (2 / 3 * c) • (1 : Matrix a a ℂ) - (B - A * N * A) =
        (1 / 2 : ℂ) • ((A - c • 1) * ((4 * c) • 1 - A) * (A - c • 1)) +
        (3 / 2 : ℂ) • ((1 - c • A) * (A - B) * (1 - c • A)) +
        (3 / 2 : ℂ) • ((A - c • 1) * B * (A - c • 1)) + A * (N - B) * A := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, Matrix.mul_assoc]
      linear_combination (norm := module) hc • (-(2 / 3 * c) • (1 : Matrix a a ℂ) -
        (1 / 2 : ℂ) • (A * (A * A)) + (3 / 2 : ℂ) • A - (1 / 2 : ℂ) • (B - A * (B * A)))
    rw [e]
    have h12 : (0 : ℂ) ≤ 1 / 2 := by
      have : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
      rw [← this]; exact Complex.zero_le_real.mpr (by norm_num)
    have h32 : (0 : ℂ) ≤ 3 / 2 := by
      have : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; ring
      rw [← this]; exact Complex.zero_le_real.mpr (by norm_num)
    exact (((herm_sandwich hAc hrA).smul h12).add ((herm_sandwich h1cA hABpsd).smul h32)).add
      ((herm_sandwich hAc hBpsd).smul h32) |>.add (herm_sandwich hAh hNBpsd)
  -- rewrite the two traces
  have ht1 : (M * P₁ * ρ * P₁).trace = (B * ρ).trace := by
    have e1 : M * P₁ * ρ * P₁ = M * P₁ * (P₂ * ρ * P₂) * P₁ := by rw [hρP₂]
    rw [e1]
    calc (M * P₁ * (P₂ * ρ * P₂) * P₁).trace
        = (P₁ * (M * P₁ * (P₂ * ρ * P₂))).trace := Matrix.trace_mul_comm _ _
      _ = (P₁ * M * P₁ * P₂ * ρ * P₂).trace := by simp only [Matrix.mul_assoc]
      _ = (P₂ * (P₁ * M * P₁ * P₂ * ρ)).trace := Matrix.trace_mul_comm _ _
      _ = (B * ρ).trace := by simp only [hB, Matrix.mul_assoc]
  have ht2 : (M * P₂ * P₁ * ρ * P₁ * P₂).trace = (A * N * A * ρ).trace := by
    have e1 : M * P₂ * P₁ * ρ * P₁ * P₂ = M * P₂ * P₁ * (P₂ * ρ * P₂) * P₁ * P₂ := by rw [hρP₂]
    rw [e1]
    calc (M * P₂ * P₁ * (P₂ * ρ * P₂) * P₁ * P₂).trace
        = ((M * P₂ * P₁ * P₂ * ρ) * (P₂ * P₁ * P₂)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P₂ * P₁ * P₂) * (M * P₂ * P₁ * P₂ * ρ)).trace := Matrix.trace_mul_comm _ _
      _ = (A * N * A * ρ).trace := by
          simp only [hA, hN, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P₂ P₂, hP₂i, ← Matrix.mul_assoc P₂ P₂, hP₂i]
  have hfin := re_trace_mul_nonneg hQ hρ.1
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, hρ.2, smul_eq_mul, mul_one, Matrix.sub_mul, Matrix.trace_sub,
    Complex.sub_re] at hfin
  rw [ht1, ht2]
  have hK : (2 / 3 * c).re = 2 / (3 * Real.sqrt 3) := by
    rw [hcdef, hcR]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    norm_num
    field_simp
  rw [hK] at hfin
  linarith
