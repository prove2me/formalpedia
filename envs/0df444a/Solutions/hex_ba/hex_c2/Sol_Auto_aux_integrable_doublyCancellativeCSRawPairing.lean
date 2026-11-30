-- Prove2me | solution 1 for Auto.aux_integrable_doublyCancellativeCSRawPairing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:49.791293+00:00
-- url     : https://prove2.me/submissions/ae73e273-bb8f-4ce2-854c-5e00f8372cd4

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_a5.hex_fd.Thm_Auto_aux_doublyCancellativeCSRawTargetIntegral_apply
public import Theorems.hex_b5.hex_5d.Thm_Auto_aux_integrable_doublyCancellativeCSRawTargetIntegrand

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
    (rho : KKernel (k + 1)) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    Integrable (fun p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) =>
      aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p *
        aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
          phi F p *
          aux_doublyCancellativeCSRawB k phi F p) := by
  have hH := aux_integrable_doublyCancellativeCSRawTargetIntegrand k rho hrho phi hphi F
  have houter := hH.integral_prod_left
  convert houter using 1
  funext p
  exact (aux_doublyCancellativeCSRawTargetIntegral_apply k rho phi F p).symm
end Auto
