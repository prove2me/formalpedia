-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCS_rawBaseIntegral_eq_rawSourceIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:40.578928+00:00
-- url     : https://prove2.me/submissions/67f207cb-9142-4fcf-9e75-09de3b0c259c

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c5.hex_dd.Thm_Auto_aux_measurePreserving_doublyCancellativeCSRawFubiniReorder
public import Theorems.hex_e4.hex_3c.Thm_Auto_aux_doublyCancellativeCSRawFubiniIntegrand_comp_reorder
public import Theorems.hex_05.hex_92.Thm_Auto_aux_integrable_doublyCancellativeCSRawFubiniIntegrand
public import Theorems.hex_2a.hex_1b.Thm_Auto_aux_doublyCancellativeCSRawFubiniIntegral_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ)
    (rho : KKernel (k + 1)) (hrho : MemW0 rho) (phi : ℝ → ℝ)
    (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    (∫ p : aux_doublyCancellativeCSRawBaseSpace k × ℝ,
      aux_doublyCancellativeCSRawBaseIntegrand k rho phi F p) =
      ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ,
        aux_doublyCancellativeCSRawSourceIntegrand k rho phi F p := by
  let H := aux_doublyCancellativeCSRawFubiniIntegrand k rho phi F
  have hH : Integrable H := by
    dsimp [H]
    exact aux_integrable_doublyCancellativeCSRawFubiniIntegrand k rho hrho phi hphi F
  calc
    (∫ p : aux_doublyCancellativeCSRawBaseSpace k × ℝ,
      aux_doublyCancellativeCSRawBaseIntegrand k rho phi F p) =
        ∫ p : aux_doublyCancellativeCSRawBaseSpace k × ℝ,
          H (aux_doublyCancellativeCSRawFubiniReorder k p) := by
            apply integral_congr_ae
            filter_upwards [] with p
            exact congrFun
              (aux_doublyCancellativeCSRawFubiniIntegrand_comp_reorder k rho phi F).symm p
    _ = ∫ q : (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) × ℝ,
        H q :=
      (aux_measurePreserving_doublyCancellativeCSRawFubiniReorder k).integral_comp' H
    _ = ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ,
        ∫ r : ℝ, H (p, r) := by
          simpa only [Measure.volume_eq_prod] using (integral_prod H hH)
    _ = ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ,
        aux_doublyCancellativeCSRawSourceIntegrand k rho phi F p := by
          apply integral_congr_ae
          filter_upwards [] with p
          exact aux_doublyCancellativeCSRawFubiniIntegral_apply k rho phi F p
end Auto
