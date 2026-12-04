-- Prove2me | solution 1 for OnlineShadow.LogRate.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T23:56:32.595252+00:00
-- url     : https://prove2.me/submissions/0750f66a-74e3-4f54-ac61-55871ac772cd

import Mathlib

open scoped Matrix ComplexOrder

namespace OnlineShadowAux

theorem idA {A : Type*} [Ring A] [Algebra ℂ A] (D Dh X F : A) (a : ℂ) :
    (a • F - Dh * D) + Dh * (1 - X) * D = a • F - Dh * X * D := by
  noncomm_ring

theorem idMain {A : Type*} [Ring A] [Algebra ℂ A] (D Dh X F : A) (a s fp : ℂ) :
    s • ((2 * a * s) • F + (Dh * D * X + X * (Dh * D))) =
      (s • Dh + X * Dh) * (s • D + D * X) + (s * s) • (a • F - Dh * D) +
        (X * (a • F - Dh * D) * X + a • (X * (fp • (1 : A) - F) * X) +
          (a * fp) • ((1 - X) + X * (1 - X) * X + (1 - X) * X * (1 - X)) +
          ((a * s * s) • F - (a * fp) • (1 : A))) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, mul_one, one_mul, mul_assoc]
  module

end OnlineShadowAux

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (F U X : Matrix ι ι ℂ) (fm fp a : ℝ)
    (hfm : 0 < fm) (hfmp : fm ≤ fp) (hfp : fp ≤ 1)
    (hFlo : (F - ((fm : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    (hFhi : (((fp : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - F).PosSemidef)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hUF : U * F = F * U) (ha : 0 ≤ a)
    (hUa : (((a : ℝ) : ℂ) • F - (U - 1)ᴴ * (U - 1)).PosSemidef)
    (hX0 : X.PosSemidef) (hX1 : (1 - X).PosSemidef) :
    ((((a * (1 + Real.sqrt (fp / fm)) : ℝ)) : ℂ) • F -
      ((1 / 2 : ℂ) • (Uᴴ * X * U + U * X * Uᴴ) - X)).PosSemidef := by
  have hfp0 : 0 < fp := lt_of_lt_of_le hfm hfmp
  set s : ℝ := Real.sqrt (fp / fm) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (div_pos hfp0 hfm)
  have hss : s * s * fm = fp := by
    rw [hs, Real.mul_self_sqrt (div_pos hfp0 hfm).le]
    field_simp
  have nn : ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ≤ ((r : ℝ) : ℂ) := fun r hr => Complex.zero_le_real.mpr hr
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hXh : Xᴴ = X := hX0.isHermitian.eq
  have hX1h : (1 - X)ᴴ = 1 - X := hX1.isHermitian.eq
  have hDh : (U - 1)ᴴ = Uᴴ - 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  have E1 : (Uᴴ - 1) * (U - 1) = 1 - Uᴴ - U + 1 := by
    have h : (Uᴴ - 1) * (U - 1) = Uᴴ * U - Uᴴ - U + 1 := by noncomm_ring
    rw [h, hUU]
  have E2 : (U - 1) * (Uᴴ - 1) = (Uᴴ - 1) * (U - 1) := by
    have h : (U - 1) * (Uᴴ - 1) = U * Uᴴ - U - Uᴴ + 1 := by noncomm_ring
    rw [h, hUU', E1]
    abel
  have hS : (Uᴴ - 1) + (U - 1) = -((Uᴴ - 1) * (U - 1)) := by
    rw [E1]
    abel
  have hN : Uᴴ * X * U + U * X * Uᴴ =
      (Uᴴ - 1) * X * (U - 1) + (U - 1) * X * (Uᴴ - 1) -
        ((Uᴴ - 1) * (U - 1) * X + X * ((Uᴴ - 1) * (U - 1))) + X + X := by
    have h1 : Uᴴ * X * U = (Uᴴ - 1) * X * (U - 1) + (Uᴴ - 1) * X + X * (U - 1) + X := by
      noncomm_ring
    have h2 : U * X * Uᴴ = (U - 1) * X * (Uᴴ - 1) + (U - 1) * X + X * (Uᴴ - 1) + X := by
      noncomm_ring
    have hb : (Uᴴ - 1) * X + (U - 1) * X = -((Uᴴ - 1) * (U - 1) * X) := by
      rw [← add_mul, hS, neg_mul]
    have hc : X * (Uᴴ - 1) + X * (U - 1) = -(X * ((Uᴴ - 1) * (U - 1))) := by
      rw [← mul_add, hS, mul_neg]
    rw [h1, h2]
    have e : (Uᴴ - 1) * X * (U - 1) + (Uᴴ - 1) * X + X * (U - 1) + X +
        ((U - 1) * X * (Uᴴ - 1) + (U - 1) * X + X * (Uᴴ - 1) + X) =
        (Uᴴ - 1) * X * (U - 1) + (U - 1) * X * (Uᴴ - 1) +
          ((Uᴴ - 1) * X + (U - 1) * X) + (X * (Uᴴ - 1) + X * (U - 1)) + X + X := by abel
    rw [e, hb, hc]
    abel
  -- positive semidefinite pieces
  have hG : (((a : ℝ) : ℂ) • F - (Uᴴ - 1) * (U - 1)).PosSemidef := by
    rw [← hDh]; exact hUa
  have hG' : (((a : ℝ) : ℂ) • F - (U - 1) * (Uᴴ - 1)).PosSemidef := by
    rw [E2]; exact hG
  have hA1 : (((a : ℝ) : ℂ) • F - (Uᴴ - 1) * X * (U - 1)).PosSemidef := by
    rw [← OnlineShadowAux.idA]
    refine hG.add ?_
    have := hX1.conjTranspose_mul_mul_same (U - 1)
    rwa [hDh] at this
  have hA2 : (((a : ℝ) : ℂ) • F - (U - 1) * X * (Uᴴ - 1)).PosSemidef := by
    rw [← OnlineShadowAux.idA]
    refine hG'.add ?_
    have := hX1.mul_mul_conjTranspose_same (U - 1)
    rwa [hDh] at this
  have hR : ((((s : ℝ) : ℂ) • (Uᴴ - 1) + X * (Uᴴ - 1)) *
      (((s : ℝ) : ℂ) • (U - 1) + (U - 1) * X)).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (((s : ℝ) : ℂ) • (U - 1) + (U - 1) * X)
    have e : (((s : ℝ) : ℂ) • (U - 1) + (U - 1) * X)ᴴ =
        ((s : ℝ) : ℂ) • (Uᴴ - 1) + X * (Uᴴ - 1) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hDh, hXh]
      simp
    rwa [e] at h
  have hP4 : (X * (((a : ℝ) : ℂ) • F - (Uᴴ - 1) * (U - 1)) * X).PosSemidef := by
    have := hG.conjTranspose_mul_mul_same X
    rwa [hXh] at this
  have hP5 : (X * (((fp : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - F) * X).PosSemidef := by
    have := hFhi.conjTranspose_mul_mul_same X
    rwa [hXh] at this
  have hP7 : (X * (1 - X) * X).PosSemidef := by
    have := hX1.conjTranspose_mul_mul_same X
    rwa [hXh] at this
  have hP8 : ((1 - X) * X * (1 - X)).PosSemidef := by
    have := hX0.conjTranspose_mul_mul_same (1 - X)
    rwa [hX1h] at this
  have hP9 : ((((a : ℝ) : ℂ) * ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ)) • F -
      (((a : ℝ) : ℂ) * ((fp : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    have h := hFlo.smul (nn (a * s * s) (by positivity))
    have e : ((a * s * s : ℝ) : ℂ) • (F - ((fm : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
        (((a : ℝ) : ℂ) * ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ)) • F -
          (((a : ℝ) : ℂ) * ((fp : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
      rw [smul_sub, smul_smul, ← hss]
      push_cast
      congr 2
      ring
    rwa [e] at h
  have hA3 := ((hR.add (hG.smul (mul_nonneg (nn s hs0.le) (nn s hs0.le)))).add
    (((hP4.add (hP5.smul (nn a ha))).add
      (((hX1.add hP7).add hP8).smul (mul_nonneg (nn a ha) (nn fp hfp0.le)))).add hP9))
  rw [← OnlineShadowAux.idMain] at hA3
  have hfin := ((hA1.add hA2).add (hA3.smul (nn s⁻¹ (inv_nonneg.mpr hs0.le)))).smul
    (nn (1 / 2) (by norm_num))
  convert hfin using 1
  rw [hN, smul_smul]
  have hsc : (((s⁻¹ : ℝ) : ℂ)) * ((s : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hs0.ne', Complex.ofReal_one]
  rw [hsc, one_smul]
  push_cast
  module
