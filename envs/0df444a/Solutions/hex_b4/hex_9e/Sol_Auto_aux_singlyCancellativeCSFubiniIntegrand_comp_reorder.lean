-- Prove2me | solution 1 for Auto.aux_singlyCancellativeCSFubiniIntegrand_comp_reorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:42:35.371215+00:00
-- url     : https://prove2.me/submissions/cafe210c-4060-4db6-a2ba-a6a455e6b8de

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_1a.hex_24.Thm_Auto_aux_singlyCancellative_product_split

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_singlyCancellativeCSFubiniIntegrand n k hk hkn rho phi F ∘
      aux_singlyCancellativeCSFubiniReorder n k =
        aux_singlyCancellativeBaseIntegrand n k hk hkn rho phi F := by
  funext p
  rcases p with ⟨y, t, r, x⟩
  unfold Function.comp aux_singlyCancellativeCSFubiniIntegrand
    aux_singlyCancellativeCSRawR aux_singlyCancellativeCSRawB
  dsimp [aux_singlyCancellativeCSFubiniReorder]
  unfold aux_singlyCancellativeBaseIntegrand
  rw [aux_singlyCancellative_product_split n k hk hkn F y r x]
  ring
end Auto
