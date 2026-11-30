-- Prove2me | solution 1 for herglotz_qform_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:54.890822+00:00
-- url     : https://prove2.me/submissions/cf3eb8e5-06ad-4328-ae8f-95f5e8c91869

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_26.hex_87.Thm_qform_bdMat
public import Theorems.hex_59.hex_71.Thm_herglotzWave_sum
public import Theorems.hex_2b.hex_92.Thm_fderiv_herglotzWave_sum
public import Theorems.hex_28.hex_5c.Thm_continuous_herglotzWave
public import Theorems.hex_be.hex_90.Thm_continuous_fderiv_herglotzWave
public import Theorems.hex_99.hex_a8.Thm_continuous_circleCurve
public import Theorems.hex_e2.hex_b3.Thm_continuous_dAng
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (k : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (C : ℝ) {m : ℕ} (a : Fin m → CircFun) (c : Fin m → ℂ) :
    qform (bdMat (fun i => trc F (herglotzWave k (a i)) r)
        (fun i => bdDer F (herglotzWave k (a i)) r) C) c =
      -(∫ θ in (0 : ℝ)..(2 * π),
            conj (herglotzWave k (∑ i, c i • a i) (F (r * exp (θ * I)))) *
              (fderiv ℝ (herglotzWave k (∑ i, c i • a i)) (F (r * exp (θ * I)))
                  (-I * dAng F r θ) -
                I * fderiv ℝ (herglotzWave k (∑ i, c i • a i)) (F (r * exp (θ * I)))
                  (dAng F r θ))).re -
        C * ∫ θ in (0 : ℝ)..(2 * π),
            ‖herglotzWave k (∑ i, c i • a i) (F (r * exp (θ * I)))‖ ^ 2 := by
  have hγ := continuous_circleCurve F hDU hF hr
  have hdA := continuous_dAng F hU hDU hF hr
  have hh : ∀ i, Continuous (trc F (herglotzWave k (a i)) r) := fun i =>
    (continuous_herglotzWave k (a i)).comp hγ
  have hd : ∀ i, Continuous (bdDer F (herglotzWave k (a i)) r) := fun i => by
    have h0 := continuous_fderiv_herglotzWave k (a i)
    have h1 : Continuous fun θ : ℝ => fderiv ℝ (herglotzWave k (a i)) (F (r * exp (θ * I)))
        (-I * dAng F r θ) := h0.comp (hγ.prodMk (continuous_const.mul hdA))
    have h2 : Continuous fun θ : ℝ => fderiv ℝ (herglotzWave k (a i)) (F (r * exp (θ * I)))
        (dAng F r θ) := h0.comp (hγ.prodMk hdA)
    exact h1.sub (continuous_const.mul h2)
  rw [qform_bdMat _ _ hh hd]
  simp only [trc, bdDer, herglotzWave_sum, fderiv_herglotzWave_sum]
  congr 3
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
