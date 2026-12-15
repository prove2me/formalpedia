-- Prove2me | solution 1 for MultiParamQEC.jnt_derivative
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:01:47.014357+00:00
-- url     : https://prove2.me/submissions/334ff6ce-f741-41b0-b833-55801e0d661e

import Mathlib
import Definitions.hex_dc.hex_a5.Def_MultiParamQEC_JNTQEC

open scoped ComplexOrder Matrix Kronecker

open MultiParamQEC

theorem solution {d a P : ℕ} (G : Fin P → Matrix (Fin d) (Fin d) ℂ)
    (PiC : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ) (hPi : IsCodeProjection PiC)
    (ψin : Fin d × Fin a → ℂ) (hin : PiC *ᵥ ψin = ψin) (T : ℝ) (j : Fin P)
    (c : Fin d × Fin a → ℂ) (hc : PiC *ᵥ c = c) :
    2 * (star c ⬝ᵥ partialDeriv (jntState G PiC ψin T) 0 j).re =
      2 * T * (star c ⬝ᵥ ((G j ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) *ᵥ
        jntState G PiC ψin T 0)).im := by
  classical
  set A : Fin P → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ :=
    fun k => PiC * (G k ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) * PiC with hA
  set g : (Fin P → ℝ) → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ :=
    fun ω => (-(Complex.I * (T : ℂ))) • ∑ k, ((ω k : ℝ) : ℂ) • A k with hg
  have hJ : jntState G PiC ψin T = fun ω => NormedSpace.exp (g ω) *ᵥ ψin := rfl
  have hg0 : g 0 = 0 := by simp [hg]
  have key : HasFDerivAt (fun ω => NormedSpace.exp (g ω) *ᵥ ψin)
      (∑ k, (ContinuousLinearMap.proj k : (Fin P → ℝ) →L[ℝ] ℝ).smulRight
        ((-(Complex.I * (T : ℂ))) • (A k *ᵥ ψin))) 0 := by
    letI : NormedRing (Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ) :=
      Matrix.linftyOpNormedAlgebra
    let L : (Fin P → ℝ) →L[ℝ] Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ :=
      ∑ k, (ContinuousLinearMap.proj k : (Fin P → ℝ) →L[ℝ] ℝ).smulRight
        ((-(Complex.I * (T : ℂ))) • A k)
    have hgL : ∀ ω, g ω = L ω := by
      intro ω
      simp only [hg, L, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_comm, Complex.coe_smul]
    have hgd : HasFDerivAt g L 0 := by
      have : g = L := funext hgL
      rw [this]; exact L.hasFDerivAt
    have h1 := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ)
    rw [← hg0] at h1
    have hexp := h1.comp (0 : Fin P → ℝ) hgd
    let mv : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ →ₗ[ℝ] (Fin d × Fin a → ℂ) :=
      { toFun := fun X => X *ᵥ ψin
        map_add' := fun X Y => by simp [Matrix.add_mulVec]
        map_smul' := fun r X => by simp [Matrix.smul_mulVec] }
    have hfull := (LinearMap.toContinuousLinearMap mv).hasFDerivAt.comp (0 : Fin P → ℝ) hexp
    refine hfull.congr_fderiv ?_
    ext ω k
    change (L ω *ᵥ ψin) k = _
    rw [← hgL ω]
    simp only [hg, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp [Finset.mul_sum, Matrix.smul_mulVec, Complex.real_smul, mul_left_comm]
  have hder : partialDeriv (jntState G PiC ψin T) 0 j =
      (-(Complex.I * (T : ℂ))) • (A j *ᵥ ψin) := by
    unfold partialDeriv
    rw [hJ, key.fderiv]
    simp [Pi.single_apply]
  have h0 : jntState G PiC ψin T 0 = ψin := by
    rw [hJ]; simp [hg0, NormedSpace.exp_zero]
  rw [hder, h0]
  have hcs : star c ᵥ* PiC = star c := by
    have := congrArg star hc
    rw [Matrix.star_mulVec, hPi.1.eq] at this
    exact this
  have hAj : star c ⬝ᵥ (A j *ᵥ ψin) =
      star c ⬝ᵥ ((G j ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) *ᵥ ψin) := by
    simp only [hA]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hin, Matrix.dotProduct_mulVec, hcs]
  rw [dotProduct_smul, smul_eq_mul, hAj]
  simp [Complex.mul_re, Complex.mul_im]
  ring
