-- Prove2me | solution 1 for Auto.aux_singlyCancellativeB2Original_eq_cubeForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:54:05.816617+00:00
-- url     : https://prove2.me/submissions/7373c5bd-64cb-459b-a8ed-1d0be89f1151

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_e4.hex_4e.Thm_Auto_aux_singlyCancellativeB2Reorder_apply
public import Theorems.hex_66.hex_61.Thm_Auto_aux_measurePreserving_singlyCancellativeB2Reorder
public import Theorems.hex_98.hex_37.Thm_Auto_aux_singlyCancellativeB2_eq_cubeForm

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
    (hInt : Integrable (aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le rho F)) :
    (∫ p : (RealVector k × RealVector k) × (ℝ × RealVector (n - k)),
      aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le rho F p) =
      cubeBrascampLiebForm n k hk hkn.le
        (aux_singlyCancellativeSliceKernel k rho) F := by
  let e := aux_singlyCancellativeB2Reorder k (n - k)
  let H : ((RealVector k × RealVector k) × RealVector (n - k)) × ℝ → ℝ :=
    aux_singlyCancellativeB2Integrand n k hk hkn.le rho F
  let O : (RealVector k × RealVector k) × (ℝ × RealVector (n - k)) → ℝ :=
    aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le rho F
  have hcomp : Integrable (H ∘ e) := by
    convert hInt using 1
    funext p
    rcases p with ⟨y, t, x⟩
    change O (y, (t, x)) = H (e (y, (t, x)))
    rw [aux_singlyCancellativeB2Reorder_apply]
    dsimp [H, O, aux_singlyCancellativeB2Integrand,
      aux_singlyCancellativeB2OriginalIntegrand]
  have hmp := aux_measurePreserving_singlyCancellativeB2Reorder k (n - k)
  have hmpinv := hmp.symm e
  have hHcomp := hmpinv.integrable_comp_of_integrable hcomp
  have hH : Integrable H := by
    simpa [Function.comp_def] using hHcomp
  calc
    (∫ p : (RealVector k × RealVector k) × (ℝ × RealVector (n - k)),
        aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le rho F p) =
        ∫ p : (RealVector k × RealVector k) × (ℝ × RealVector (n - k)), H (e p) := by
          apply integral_congr_ae
          filter_upwards [] with p
          rcases p with ⟨y, t, x⟩
          change O (y, (t, x)) = H (e (y, (t, x)))
          rw [aux_singlyCancellativeB2Reorder_apply]
          rfl
    _ = ∫ q : ((RealVector k × RealVector k) × RealVector (n - k)) × ℝ, H q :=
      hmp.integral_comp' H
    _ = cubeBrascampLiebForm n k hk hkn.le
        (aux_singlyCancellativeSliceKernel k rho) F := by
      exact aux_singlyCancellativeB2_eq_cubeForm n k hk hkn rho F hH
end Auto
