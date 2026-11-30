-- Prove2me | solution 1 for Auto.aux_singlyCancellativeOriginalIntegrand_comp_baseChangeGeneral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:34:12.969018+00:00
-- url     : https://prove2.me/submissions/9ae8d9fe-17bf-4213-bc1b-df799951a489

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_ff.hex_a8.Thm_Auto_aux_coordinateSum_eraseVector

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F ∘
      aux_singlyCancellativeBaseChangeGeneral n k =
        aux_singlyCancellativeBaseIntegrand n k hk hkn rho phi F := by
  funext p
  rcases p with ⟨y, t, r, x⟩
  unfold aux_singlyCancellativeOriginalIntegrand aux_singlyCancellativeBaseIntegrand
    aux_singlyCancellativeBaseChangeGeneral
  simp only [Function.comp_apply]
  have hErase : eraseVector (0 : Fin (n - k + 1)) (Fin.cons r x) = x := by
    funext i
    simp [eraseVector]
  rw [aux_coordinateSum_eraseVector (n - k) (0 : Fin (n - k + 1)) (Fin.cons r x)]
  rw [hErase]
  have hscalar : coordinateSum y.1 +
      ((Fin.cons r x : RealVector (n - k + 1)) 0 + coordinateSum x) - (r - t) =
      coordinateSum y.1 + t + coordinateSum x := by
    simp
    ring
  rw [hscalar]
end Auto
