-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSPairingScalarSwap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:10:45.625557+00:00
-- url     : https://prove2.me/submissions/27b00452-777d-4aba-848c-69a00d4457f6

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_70.hex_18.Thm_Auto_aux_prismTailSplitEquiv_apply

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
    (y : RealVector (k + 1) × RealVector (k + 1)) (t : ℝ) (x : RealVector 1) :
    aux_doublyCancellativeCSPairingScalarSwap k (y, (t, x)) =
      (y, (x 0, fun _ => t)) := by
  unfold aux_doublyCancellativeCSPairingScalarSwap
  congr 1
  let e0 := aux_prismTailSplitEquiv 1 (0 : Fin 2)
  have hsplit : e0.symm (t, x) = Fin.cons t x := by
    apply e0.injective
    rw [MeasurableEquiv.apply_symm_apply, aux_prismTailSplitEquiv_apply]
    apply Prod.ext
    · simp
    · funext i
      simp [eraseVector]
  rw [show (aux_prismTailSplitEquiv 1 (0 : Fin 2)).symm (t, x) = Fin.cons t x by
    exact hsplit]
  rw [aux_prismTailSplitEquiv_apply]
  apply Prod.ext
  · simp
  · funext i
    fin_cases i
    simp [eraseVector]
end Auto
