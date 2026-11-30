-- Prove2me | solution 1 for Auto.aux_coordinateSum_fibreTranslate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:05:23.332171+00:00
-- url     : https://prove2.me/submissions/cd2a4996-4897-412e-85d0-a2aedf6cc7b4

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_40.hex_d1.Thm_Auto_aux_coordinateSum_add


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (j : Fin d) (q : ℝ)
    (p : RealVector d) :
    coordinateSum (aux_fibreTranslate d j q p) = coordinateSum p + q := by
  rw [aux_fibreTranslate, aux_coordinateSum_add]
  congr 1
  change ∑ x : Fin d, q * (Pi.single j (1 : ℝ) : RealVector d) x = q
  rw [← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
end Auto
