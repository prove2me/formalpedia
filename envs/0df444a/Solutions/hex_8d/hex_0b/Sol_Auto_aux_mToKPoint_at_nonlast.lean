-- Prove2me | solution 1 for Auto.aux_mToKPoint_at_nonlast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:51:38.273242+00:00
-- url     : https://prove2.me/submissions/465a2dbd-8147-496f-905b-d501802891a6

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_76.hex_30.Thm_Auto_aux_nonlastIndex_castSucc
public import Theorems.hex_c4.hex_4b.Thm_Auto_aux_nonlastIndex_lt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (i : Fin (d + 2)) (hi : i ≠ Fin.last (d + 1))
    (z : RealVector (d + 2) × ℝ) (r : RealVector d) (q : ℝ) :
    ((mToKPoint (d + 2) (by omega) z
        ((aux_nonlastIndex (d + 1) i hi).insertNth q r)).1 i,
      (mToKPoint (d + 2) (by omega) z
        ((aux_nonlastIndex (d + 1) i hi).insertNth q r)).2 i) =
      (z.1 i + q, q) := by
  let j : Fin (d + 1) := aux_nonlastIndex (d + 1) i hi
  have hj : j.castSucc = i := aux_nonlastIndex_castSucc (d + 1) i hi
  have htop : (⟨d + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) := Fin.ext rfl
  have hi_top : i ≠ (⟨d + 1, by omega⟩ : Fin (d + 2)) := by
    rw [htop]
    exact hi
  have hi_lt := aux_nonlastIndex_lt (d + 1) i hi
  have hcast : (⟨i.1, hi_lt⟩ : Fin (d + 1)) = j := by
    apply Fin.eq_of_val_eq
    change i.1 = j.1
    simp [j, aux_nonlastIndex]
  have hins : (j.insertNth q r : RealVector (d + 1)) j = q := by
    exact Fin.insertNth_apply_same (α := fun _ : Fin (d + 1) => ℝ) j q r
  have hins' : ((aux_nonlastIndex (d + 1) i hi).insertNth q r : RealVector (d + 1)) j = q := by
    simp [j]
  apply Prod.ext
  · simp [mToKPoint, lastIndex, hi_top, hcast, hins']
  · simp [mToKPoint, lastIndex, hi_top, hcast, hins']
end Auto
