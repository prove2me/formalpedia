-- Prove2me | solution 1 for Auto.aux_prod_cubeCorners_snoc_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:10:25.669373+00:00
-- url     : https://prove2.me/submissions/57171411-4557-44b4-bcb2-b623a35de916

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b1.hex_97.Thm_Auto_aux_prod_cubeCorners_snoc

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {M : Type*} [CommMonoid M] (k : ℕ)
    (f : (Fin (k + 1) → Fin 2) → M) :
    (∏ h : Fin (k + 1) → Fin 2, f h) =
      ∏ h : Fin k → Fin 2, f (Fin.snoc h 0) * f (Fin.snoc h 1) := by
  rw [aux_prod_cubeCorners_snoc]
  apply Finset.prod_congr rfl
  intro h _
  simp
end Auto
