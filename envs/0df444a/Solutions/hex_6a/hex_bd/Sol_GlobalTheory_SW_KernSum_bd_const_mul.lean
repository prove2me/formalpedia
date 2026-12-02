-- Prove2me | solution 1 for GlobalTheory.SW.KernSum.bd_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:20:31.670078+00:00
-- url     : https://prove2.me/submissions/81aaf8f1-72b9-4858-bbab-e9864d3e3ba5

import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul

set_option autoImplicit false
open scoped BigOperators
open GlobalTheory.SW.KernSum
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)

theorem solution {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {σ : Type} (P Q : MvPolynomial σ ℂ) (u : σ → W) (c : ℂ)
    {F : W × W → ℂ} (hF : ∀ p, AnalyticAt ℂ F p) :
    bd P Q u (fun p => c * F p) = c * bd P Q u F := by
  have hi (n : ℕ) (H : W → ℂ) :
      iteratedFDeriv ℂ n (c • H) = c • iteratedFDeriv ℂ n H := by
    induction n with
    | zero =>
        funext x
        ext v
        simp only [ContinuousMultilinearMap.smul_apply, Pi.smul_apply,
          iteratedFDeriv_zero_apply]
    | succ n ih =>
        funext x
        ext v
        simp only [ContinuousMultilinearMap.smul_apply, Pi.smul_apply,
          iteratedFDeriv_succ_apply_left, ih, ContinuousLinearMap.smul_apply]
        have hd := fderiv_const_smul_field (𝕜 := ℂ)
          (f := iteratedFDeriv ℂ n H) c
        simpa only [Pi.smul_apply, ContinuousLinearMap.smul_apply,
          ContinuousMultilinearMap.smul_apply] using
          congrArg (fun L : W → (W →L[ℂ] (W [×n]→L[ℂ] ℂ)) =>
            L x (v 0) (Fin.tail v)) hd
  have hp (R : MvPolynomial σ ℂ) (H : W → ℂ) (x : W) :
      polyDeriv R u (fun y => c * H y) x = c * polyDeriv R u H x := by
    change polyDeriv R u (c • H) x = c * polyDeriv R u H x
    simp only [polyDeriv, hi, Pi.smul_apply, ContinuousMultilinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  simp only [bd, hp]
