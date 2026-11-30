-- Prove2me | solution 1 for Auto.aux_measurePreserving_mToKReassociate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:28:16.001269+00:00
-- url     : https://prove2.me/submissions/9c60a2be-306a-4952-8d0b-a06c844470ad

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) :
    MeasurePreserving (aux_mToKReassociate k)
    (((volume : Measure (RealVector k)).prod (volume : Measure ℝ)).prod
      (volume : Measure (RealVector (k - 1))))
    ((volume : Measure (RealVector k)).prod
      ((volume : Measure (RealVector (k - 1))).prod (volume : Measure ℝ))) := by
  have hswap := aux_volume_preserving_prod_swap
    (E := ℝ) (F := RealVector (k - 1))
    (volume : Measure ℝ) (volume : Measure (RealVector (k - 1)))
  have hprod := (MeasurePreserving.id (volume : Measure (RealVector k))).prod hswap
  have hassoc := measurePreserving_prodAssoc
    (volume : Measure (RealVector k)) (volume : Measure ℝ)
    (volume : Measure (RealVector (k - 1)))
  convert hprod.comp hassoc using 1; rfl
end Auto
