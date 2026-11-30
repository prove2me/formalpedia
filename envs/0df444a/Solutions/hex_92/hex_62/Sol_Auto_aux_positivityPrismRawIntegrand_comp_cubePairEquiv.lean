-- Prove2me | solution 1 for Auto.aux_positivityPrismRawIntegrand_comp_cubePairEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:56:05.412135+00:00
-- url     : https://prove2.me/submissions/097af482-3668-4f56-9104-7d2e74b7a6e3

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_17.hex_56.Thm_Auto_aux_coordinateSum_positivityCoordinatePerm
public import Theorems.hex_88.hex_2d.Thm_Auto_aux_positivityFullCoordinatePerm_prismProduct_symm
public import Theorems.hex_cd.hex_09.Thm_Auto_aux_positivityKernel_conj_coordinatePerm
public import Theorems.hex_ff.hex_0f.Thm_Auto_aux_positivityCubePairEquiv_apply
public import Theorems.hex_d2.hex_fc.Thm_Auto_aux_positivityPrecomposeTuple_apply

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
    (n k : ℕ) (hkn : k + 1 ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (i : Fin (k + 1)) (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (y : RealVector (k + 1) × RealVector (k + 1))
    (x : RealVector (n - (k + 1) + 1)) :
    aux_positivityPrismRawIntegrand n k hkn
      (positivityKernel k rho phi (Fin.last k))
      (fun a z => aux_positivityPrecomposeTuple n k hkn i F a z)
      (aux_positivityCubePairEquiv k i y) x =
    aux_positivityPrismRawIntegrand n k hkn
      (positivityKernel k rho phi i) (fun a z => F a z) y x := by
  rw [aux_positivityCubePairEquiv_apply]
  dsimp only [aux_positivityPrismRawIntegrand]
  rw [← (aux_positivityCoordinatePerm k i).map_sub]
  rw [aux_coordinateSum_positivityCoordinatePerm]
  have hkernel :
      positivityKernel k rho phi (Fin.last k)
        (aux_positivityCoordinatePerm k i (y.2 - y.1),
          coordinateSum y.1 + coordinateSum x) =
        positivityKernel k rho phi i
          (y.2 - y.1, coordinateSum y.1 + coordinateSum x) := by
    simpa using
      (aux_positivityKernel_conj_coordinatePerm k rho phi i
        (y.2 - y.1, coordinateSum y.1 + coordinateSum x)).symm
  rw [hkernel]
  simp_rw [aux_positivityPrecomposeTuple_apply]
  congr 1
  simpa using
    (aux_positivityFullCoordinatePerm_prismProduct_symm n k hkn i
      (fun a z => F a z) y x)
end Auto
