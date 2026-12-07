-- Prove2me | solution 2 for Auto.aux_prismTailMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:07:51.835542+00:00
-- url     : https://prove2.me/submissions/96891fb4-2a49-4a55-b8b2-fd387ad63c07

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
theorem solution {k d : ℕ} (s : ℝ) (a : RealVector k)
    (t : RealVector d) :
    aux_prismTailMap (0 : Fin (d + 1)) s a t = t := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
