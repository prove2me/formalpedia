-- Prove2me | solution 1 for Auto.aux_integrable_doublyCancellativeCSRawSourceIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:04.100532+00:00
-- url     : https://prove2.me/submissions/59e2030d-dbd4-464f-8613-e72115465b60

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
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
    (rho : KKernel (k + 1)) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    Integrable (aux_doublyCancellativeCSRawSourceIntegrand k rho phi F) := by
  have hH := aux_integrable_doublyCancellativeCSRawFubiniIntegrand k rho hrho phi hphi F
  have houter := hH.integral_prod_left
  convert houter using 1
  funext p
  exact (aux_doublyCancellativeCSRawFubiniIntegral_apply k rho phi F p).symm
end Auto
