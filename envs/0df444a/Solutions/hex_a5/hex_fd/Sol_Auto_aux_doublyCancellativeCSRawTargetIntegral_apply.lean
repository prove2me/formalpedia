-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSRawTargetIntegral_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:24.431878+00:00
-- url     : https://prove2.me/submissions/7ff04cb8-8467-4418-8700-ab8e41260dff

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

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
    (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ)
    (p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)) :
    (∫ s : ℝ, aux_doublyCancellativeCSRawTargetIntegrand k rho phi F (p, s)) =
      aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p *
        aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi F p *
          aux_doublyCancellativeCSRawB k phi F p := by
  unfold aux_doublyCancellativeCSRawTargetIntegrand aux_doublyCancellativeCSRawB
  change (∫ s : ℝ,
      aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p *
        aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi F p *
          (phi (s - coordinateSum p.2.2) *
            aux_singlyCancellativeBProduct (k + 1 + 1) (k + 1) (by omega) (by omega)
              F p.1 (fun _ => s))) = _
  rw [integral_const_mul]
end Auto
