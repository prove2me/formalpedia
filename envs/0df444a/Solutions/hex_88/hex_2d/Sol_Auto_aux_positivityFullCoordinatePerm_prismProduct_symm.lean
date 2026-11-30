-- Prove2me | solution 1 for Auto.aux_positivityFullCoordinatePerm_prismProduct_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:48:40.781563+00:00
-- url     : https://prove2.me/submissions/4052b421-2ae9-4725-af8e-94c4cd5acaee

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_29.hex_71.Thm_Auto_aux_positivityFullCoordinatePerm_prismProduct

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (F : Fin n → RealVector n → ℝ)
    (y : RealVector (k + 1) × RealVector (k + 1))
    (x : RealVector (n - (k + 1) + 1)) :
    (∏ h : Fin (k + 1) → Fin 2,
      ∏ j : Fin (n - (k + 1) + 1),
        F (prismIndex (by omega) hkn j)
          ((aux_positivityFullCoordinatePerm n k hkn i).symm
            (prismPoint (by omega) hkn
              (aux_positivityCoordinatePerm k i y.1,
                aux_positivityCoordinatePerm k i y.2) x h j))) =
      ∏ h : Fin (k + 1) → Fin 2,
        ∏ j : Fin (n - (k + 1) + 1),
          F (prismIndex (by omega) hkn j)
            (prismPoint (by omega) hkn y x h j) := by
  let G : Fin n → RealVector n → ℝ := fun a z =>
    F a ((aux_positivityFullCoordinatePerm n k hkn i).symm z)
  have h := aux_positivityFullCoordinatePerm_prismProduct n k hkn i G y x
  simpa only [G, ContinuousLinearEquiv.symm_apply_apply] using h.symm
end Auto
