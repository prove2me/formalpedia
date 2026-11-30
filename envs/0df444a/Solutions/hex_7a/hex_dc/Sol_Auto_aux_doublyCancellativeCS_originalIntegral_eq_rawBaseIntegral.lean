-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCS_originalIntegral_eq_rawBaseIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:56.013988+00:00
-- url     : https://prove2.me/submissions/e45b1609-7573-4ee8-b0ef-d5aa70807acb

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_e4.hex_db.Thm_Auto_aux_measurePreserving_doublyCancellativeCSRawBaseChange
public import Theorems.hex_1d.hex_2c.Thm_Auto_aux_doublyCancellativeCSOriginalIntegrand_comp_rawBaseChange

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
    (hmeas : AEStronglyMeasurable
      (aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
        (by omega) (by omega) rho phi F) volume) :
    (∫ p : aux_doublyCancellativeCSOriginalSpace (k + 1 + 1) (k + 1),
      aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
        (by omega) (by omega) rho phi F p) =
      ∫ p : aux_doublyCancellativeCSRawBaseSpace k × ℝ,
        aux_doublyCancellativeCSRawBaseIntegrand k rho phi F p := by
  have hmp : MeasurePreserving (aux_doublyCancellativeCSRawBaseChange k)
      (volume : Measure (aux_doublyCancellativeCSRawBaseSpace k × ℝ))
      (volume : Measure (aux_doublyCancellativeCSOriginalSpace (k + 1 + 1) (k + 1))) :=
    aux_measurePreserving_doublyCancellativeCSRawBaseChange k
  have hchange := MeasureTheory.integral_map hmp.measurable.aemeasurable
    (show AEStronglyMeasurable
      (aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
        (by omega) (by omega) rho phi F)
      (Measure.map (aux_doublyCancellativeCSRawBaseChange k) volume) by
        simpa [hmp.map_eq] using hmeas)
  rw [hmp.map_eq] at hchange
  calc
    (∫ p : aux_doublyCancellativeCSOriginalSpace (k + 1 + 1) (k + 1),
      aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
        (by omega) (by omega) rho phi F p) =
      ∫ p : aux_doublyCancellativeCSRawBaseSpace k × ℝ,
        aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
          (by omega) (by omega) rho phi F (aux_doublyCancellativeCSRawBaseChange k p) := by
          simpa [aux_doublyCancellativeCSRawBaseChange] using hchange
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with p
      exact congrFun
        (aux_doublyCancellativeCSOriginalIntegrand_comp_rawBaseChange k rho phi F) p
end Auto
