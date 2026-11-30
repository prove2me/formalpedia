-- Prove2me | solution 1 for Auto.aux_singlyCancellativeB2_eq_cubeForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:46:47.519132+00:00
-- url     : https://prove2.me/submissions/586c1ad3-f71f-4b64-816a-b4c587180449

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c4.hex_ac.Thm_Auto_aux_singlyCancellative_scalarTranslationIntegral

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) (rho : KKernel k) (F : RealVector n → ℝ)
    (hInt : Integrable (aux_singlyCancellativeB2Integrand n k hk hkn.le rho F)) :
    (∫ p : ((RealVector k × RealVector k) × RealVector (n - k)) × ℝ,
      aux_singlyCancellativeB2Integrand n k hk hkn.le rho F p) =
      cubeBrascampLiebForm n k hk hkn.le
        (aux_singlyCancellativeSliceKernel k rho) F := by
  let X := (RealVector k × RealVector k) × RealVector (n - k)
  let H : X × ℝ → ℝ := aux_singlyCancellativeB2Integrand n k hk hkn.le rho F
  have hH : Integrable H ((volume : Measure X).prod (volume : Measure ℝ)) := by
    simpa only [H, X, Measure.volume_eq_prod] using hInt
  have hinner (a : X) :
      (∫ q : ℝ, H (a, q)) =
        aux_singlyCancellativeSliceKernel k rho (a.1.2 - a.1.1) *
          (∏ h : Fin k → Fin 2,
            F (concatVector n k hkn.le (cubeCorner a.1 h) a.2)) ^ 2 := by
    dsimp [H, aux_singlyCancellativeB2Integrand]
    rw [integral_mul_const]
    have htranslate :
        (∫ q : ℝ, |rho (a.1.2 - a.1.1,
          coordinateSum a.1.1 + q + coordinateSum a.2)|) =
          ∫ q : ℝ, |rho (a.1.2 - a.1.1, q)| := by
      calc
        (∫ q : ℝ, |rho (a.1.2 - a.1.1,
          coordinateSum a.1.1 + q + coordinateSum a.2)|) =
          ∫ q : ℝ, |rho (a.1.2 - a.1.1,
            (coordinateSum a.1.1 + coordinateSum a.2) + q)| := by
              apply integral_congr_ae
              filter_upwards [] with q
              congr 1
              congr 1
              apply Prod.ext
              · rfl
              · ring
        _ = ∫ q : ℝ, |rho (a.1.2 - a.1.1, q)| :=
          aux_singlyCancellative_scalarTranslationIntegral
            (coordinateSum a.1.1 + coordinateSum a.2)
            (fun q : ℝ => |rho (a.1.2 - a.1.1, q)|)
    rw [htranslate]
    rfl
  let G : X → ℝ := fun a =>
    aux_singlyCancellativeSliceKernel k rho (a.1.2 - a.1.1) *
      (∏ h : Fin k → Fin 2,
        F (concatVector n k hkn.le (cubeCorner a.1 h) a.2)) ^ 2
  have hG : Integrable G (volume : Measure X) := by
    have h := hH.integral_prod_left
    convert h using 1
    funext a
    exact (hinner a).symm
  have hGprod : Integrable G
      ((volume : Measure (RealVector k × RealVector k)).prod
        (volume : Measure (RealVector (n - k)))) := by
    simpa only [X, Measure.volume_eq_prod] using hG
  have hmin : min (n - k) 1 = 1 := by omega
  change (∫ p : X × ℝ, H p) = _
  calc
    (∫ p : X × ℝ, H p) = ∫ a : X, ∫ q : ℝ, H (a, q) := by
      simpa only [Measure.volume_eq_prod] using (integral_prod H hH)
    _ = ∫ a : X, G a := by
      apply integral_congr_ae
      filter_upwards [] with a
      exact hinner a
    _ = ∫ y : RealVector k × RealVector k, ∫ x : RealVector (n - k), G (y, x) := by
      simpa only [X, Measure.volume_eq_prod] using (integral_prod G hGprod)
    _ = cubeBrascampLiebForm n k hk hkn.le
        (aux_singlyCancellativeSliceKernel k rho) F := by
      unfold cubeBrascampLiebForm
      simp only [G, hmin, pow_one]
end Auto
