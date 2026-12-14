-- Prove2me | solution 1 for FoxmanQFT.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:08:36.416938+00:00
-- url     : https://prove2.me/submissions/ec2c176c-e858-4bb3-81c8-37ca726e0cee

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

open Matrix

namespace P2M_a39d7273

open scoped Matrix.Norms.L2Operator

lemma specNorm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    QAlgorithms.specNorm A = ‖A‖ := rfl

lemma norm_one_le' {ι : Type*} [Fintype ι] [DecidableEq ι] : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem main {ι : Type*} [Fintype ι] [DecidableEq ι] (Mg Mh Bm Cm : Matrix ι ι ℂ) (c ε : ℝ)
    (hBg : Bmᴴ * Mg * Bm = 1) (hCh : Cmᴴ * Mh * Cm = 1) (hc : 0 < c)
    (hA8 : QAlgorithms.specNorm (((1 / c : ℝ) : ℂ) • (Bmᴴ * Mh * Bm) - 1) ≤ ε) (hε : ε < 1) :
    QAlgorithms.specNorm (((c : ℝ) : ℂ) • (Cmᴴ * Mg * Cm) - 1) ≤ ε / (1 - ε) := by
  rw [P2M_a39d7273.specNorm_eq] at hA8 ⊢
  -- invertibility facts
  have hB : Bm * (Bmᴴ * Mg) = 1 := mul_eq_one_comm.mp hBg
  have hC : Cm * (Cmᴴ * Mh) = 1 := mul_eq_one_comm.mp hCh
  have hPg : Bm * Bmᴴ * Mg = 1 := by rw [Matrix.mul_assoc]; exact hB
  have hPh : Cm * Cmᴴ * Mh = 1 := by rw [Matrix.mul_assoc]; exact hC
  have hPg' : Mg * (Bm * Bmᴴ) = 1 := mul_eq_one_comm.mp hPg
  have hPh' : Mh * (Cm * Cmᴴ) = 1 := mul_eq_one_comm.mp hPh
  -- Mg is Hermitian
  have hMgH : Mgᴴ = Mg := by
    have h1 : Mgᴴ * (Bm * Bmᴴ) = 1 := by
      have := congrArg Matrix.conjTranspose hPg
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_one] at this
      exact this
    calc Mgᴴ = Mgᴴ * (Bm * Bmᴴ * Mg) := by rw [hPg, Matrix.mul_one]
      _ = (Mgᴴ * (Bm * Bmᴴ)) * Mg := by simp only [Matrix.mul_assoc]
      _ = Mg := by rw [h1, Matrix.one_mul]
  set Y : Matrix ι ι ℂ := Bmᴴ * Mg * Cm with hY
  set H : Matrix ι ι ℂ := ((1 / c : ℝ) : ℂ) • (Bmᴴ * Mh * Bm) with hH
  have hYH : Yᴴ = Cmᴴ * Mg * Bm := by
    rw [hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hMgH, Matrix.mul_assoc]
  have hcne : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  -- Y^H Y = C^H Mg C
  have hYY : Yᴴ * Y = Cmᴴ * Mg * Cm := by
    rw [hYH, hY]
    calc Cmᴴ * Mg * Bm * (Bmᴴ * Mg * Cm) = Cmᴴ * (Mg * (Bm * Bmᴴ * Mg)) * Cm := by
          simp only [Matrix.mul_assoc]
      _ = Cmᴴ * Mg * Cm := by rw [hPg, Matrix.mul_one]
  -- Y^H (B^H Mh B) Y = 1
  have hYBY : Yᴴ * (Bmᴴ * Mh * Bm) * Y = 1 := by
    rw [hYH, hY]
    calc Cmᴴ * Mg * Bm * (Bmᴴ * Mh * Bm) * (Bmᴴ * Mg * Cm)
        = Cmᴴ * (Mg * (Bm * Bmᴴ)) * Mh * (Bm * Bmᴴ * Mg) * Cm := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPg, hPg', Matrix.mul_one, Matrix.mul_one, hCh]
  -- the key identity
  have hkey : ((c : ℝ) : ℂ) • (Cmᴴ * Mg * Cm) - 1 = (((c : ℝ) : ℂ) • Yᴴ) * (1 - H) * Y := by
    have e1 : (((c : ℝ) : ℂ) • Yᴴ) * (1 - H) * Y = ((c : ℝ) : ℂ) • (Yᴴ * Y) -
        (((1 / c : ℝ) : ℂ) * ((c : ℝ) : ℂ)) • (Yᴴ * (Bmᴴ * Mh * Bm) * Y) := by
      rw [hH]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
    rw [e1, hYY, hYBY, ← Complex.ofReal_mul, one_div_mul_cancel hc.ne', Complex.ofReal_one, one_smul]
  -- K = c Y Y^H is the inverse of H
  have hHK : H * (((c : ℝ) : ℂ) • (Y * Yᴴ)) = 1 := by
    rw [hH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      one_div_mul_cancel hc.ne', Complex.ofReal_one, one_smul, hY, hYH]
    calc Bmᴴ * Mh * Bm * (Bmᴴ * Mg * Cm * (Cmᴴ * Mg * Bm))
        = Bmᴴ * Mh * (Bm * Bmᴴ * Mg) * (Cm * Cmᴴ) * Mg * Bm := by simp only [Matrix.mul_assoc]
      _ = Bmᴴ * (Mh * (Cm * Cmᴴ)) * Mg * Bm := by rw [hPg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPh', Matrix.mul_one, hBg]
  -- norm estimates
  set D : Matrix ι ι ℂ := H - 1 with hD
  set K : Matrix ι ι ℂ := ((c : ℝ) : ℂ) • (Y * Yᴴ) with hK
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) hA8
  have h1ε : 0 < 1 - ε := by linarith
  have hnormc : ‖((c : ℝ) : ℂ)‖ = c := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hKnorm : ‖K‖ = c * (‖Y‖ * ‖Y‖) := by
    rw [hK, norm_smul, hnormc]
    congr 1
    have := Matrix.l2_opNorm_conjTranspose_mul_self Yᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at this
    exact this
  have hKbound : ‖K‖ ≤ 1 / (1 - ε) := by
    have hKeq : K = 1 - D * K := by
      rw [hD, Matrix.sub_mul, hHK, Matrix.one_mul]; abel
    have h2 : ‖K‖ ≤ 1 + ε * ‖K‖ := by
      calc ‖K‖ = ‖1 - D * K‖ := by rw [← hKeq]
        _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖D * K‖ := norm_sub_le _ _
        _ ≤ 1 + ‖D‖ * ‖K‖ := add_le_add P2M_a39d7273.norm_one_le' (norm_mul_le _ _)
        _ ≤ 1 + ε * ‖K‖ := by gcongr
    rw [le_div_iff₀ h1ε]
    nlinarith
  have hYn : 0 ≤ ‖Y‖ := norm_nonneg _
  calc ‖((c : ℝ) : ℂ) • (Cmᴴ * Mg * Cm) - 1‖ = ‖(((c : ℝ) : ℂ) • Yᴴ) * (1 - H) * Y‖ := by rw [hkey]
    _ ≤ ‖((c : ℝ) : ℂ) • Yᴴ‖ * ‖1 - H‖ * ‖Y‖ := by
        refine le_trans (norm_mul_le _ _) ?_
        gcongr
        exact norm_mul_le _ _
    _ = ‖K‖ * ‖D‖ := by
        rw [norm_smul, hnormc, Matrix.l2_opNorm_conjTranspose, hKnorm, hD, norm_sub_rev]
        ring
    _ ≤ (1 / (1 - ε)) * ε := by
        gcongr
    _ = ε / (1 - ε) := by ring

end P2M_a39d7273

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (Mg Mh Bm Cm : Matrix ι ι ℂ) (c ε : ℝ)
    (hBg : Bmᴴ * Mg * Bm = 1) (hCh : Cmᴴ * Mh * Cm = 1) (hc : 0 < c)
    (hA8 : QAlgorithms.specNorm (((1 / c : ℝ) : ℂ) • (Bmᴴ * Mh * Bm) - 1) ≤ ε) (hε : ε < 1) :
    QAlgorithms.specNorm (((c : ℝ) : ℂ) • (Cmᴴ * Mg * Cm) - 1) ≤ ε / (1 - ε) :=
  P2M_a39d7273.main Mg Mh Bm Cm c ε hBg hCh hc hA8 hε
