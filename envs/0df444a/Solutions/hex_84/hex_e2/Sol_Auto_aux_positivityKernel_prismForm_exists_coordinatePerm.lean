-- Prove2me | solution 1 for Auto.aux_positivityKernel_prismForm_exists_coordinatePerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:03:13.273307+00:00
-- url     : https://prove2.me/submissions/f9f53c2e-0c91-47b3-b015-9a4cea8c9810

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_9e.hex_cd.Thm_Auto_aux_measurePreserving_positivityCubePairEquiv
public import Theorems.hex_92.hex_62.Thm_Auto_aux_positivityPrismRawIntegrand_comp_cubePairEquiv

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
    (n k : ℕ) (_hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (rho : KKernel k) (phi : ℝ → ℝ) (i : Fin (k + 1))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    ∃ Fpre : Fin n → SchwartzMap (RealVector n) ℝ,
      prismBrascampLiebForm n (k + 1) (by omega) hkn
        (positivityKernel k rho phi i) (fun a z => F a z) =
      prismBrascampLiebForm n (k + 1) (by omega) hkn
        (positivityKernel k rho phi (Fin.last k)) (fun a z => Fpre a z) := by
  classical
  let Fpre := aux_positivityPrecomposeTuple n k hkn i F
  refine ⟨Fpre, ?_⟩
  calc
    prismBrascampLiebForm n (k + 1) (by omega) hkn
        (positivityKernel k rho phi i) (fun a z => F a z) =
      ∫ y, ∫ x,
        aux_positivityPrismRawIntegrand n k hkn
          (positivityKernel k rho phi i) (fun a z => F a z) y x := by rfl
    _ = ∫ y, ∫ x,
        aux_positivityPrismRawIntegrand n k hkn
          (positivityKernel k rho phi (Fin.last k))
          (fun a z => Fpre a z) (aux_positivityCubePairEquiv k i y) x := by
      apply integral_congr_ae
      filter_upwards [] with y
      apply integral_congr_ae
      filter_upwards [] with x
      exact (aux_positivityPrismRawIntegrand_comp_cubePairEquiv n k hkn rho phi i F y x).symm
    _ = ∫ y, ∫ x,
        aux_positivityPrismRawIntegrand n k hkn
          (positivityKernel k rho phi (Fin.last k)) (fun a z => Fpre a z) y x :=
      (aux_measurePreserving_positivityCubePairEquiv k i).integral_comp'
        (fun y => ∫ x,
          aux_positivityPrismRawIntegrand n k hkn
            (positivityKernel k rho phi (Fin.last k)) (fun a z => Fpre a z) y x)
    _ = prismBrascampLiebForm n (k + 1) (by omega) hkn
        (positivityKernel k rho phi (Fin.last k)) (fun a z => Fpre a z) := by rfl
end Auto
