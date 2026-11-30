-- Prove2me | solution 1 for Auto.aux_integrable_doublyCancellativeCSRawTargetIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:01.890916+00:00
-- url     : https://prove2.me/submissions/0e924e7f-4738-4310-be0c-d6bae544101f

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_71.hex_ca.Thm_Auto_aux_measurePreserving_doublyCancellativeRawPairingShear
public import Theorems.hex_af.hex_73.Thm_Auto_aux_integrable_doublyCancellativeCSRawSourceIntegrand
public import Theorems.hex_b7.hex_b1.Thm_Auto_aux_doublyCancellativeCSRawTargetIntegrand_comp_shear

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
    Integrable (aux_doublyCancellativeCSRawTargetIntegrand k rho phi F) := by
  have hsource := aux_integrable_doublyCancellativeCSRawSourceIntegrand
    k rho hrho phi hphi F
  have hinv := (aux_measurePreserving_doublyCancellativeRawPairingShear k).symm
    (aux_doublyCancellativeRawPairingShear k)
  have htarget := hinv.integrable_comp_of_integrable hsource
  have hEq : aux_doublyCancellativeCSRawSourceIntegrand k rho phi F ∘
      ((aux_doublyCancellativeRawPairingShear k).symm :
        aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ →
          aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) =
      aux_doublyCancellativeCSRawTargetIntegrand k rho phi F := by
    funext p
    have h := congrFun (aux_doublyCancellativeCSRawTargetIntegrand_comp_shear
      k rho phi F) ((aux_doublyCancellativeRawPairingShear k).symm p)
    simpa [Function.comp_def] using h.symm
  rw [hEq] at htarget
  exact htarget
end Auto
