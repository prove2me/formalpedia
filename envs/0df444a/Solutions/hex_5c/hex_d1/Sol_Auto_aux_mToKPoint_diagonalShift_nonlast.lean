-- Prove2me | solution 1 for Auto.aux_mToKPoint_diagonalShift_nonlast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:09:53.916733+00:00
-- url     : https://prove2.me/submissions/0e3e1241-a3e1-4e2a-bcc5-32bbc41ace6b

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_a6.hex_fa.Thm_Auto_aux_coordinateSum_fibreTranslate
public import Theorems.hex_16.hex_5f.Thm_Auto_aux_mToKPoint_fst_last
public import Theorems.hex_59.hex_d3.Thm_Auto_aux_mToKPoint_snd_last
public import Theorems.hex_2b.hex_80.Thm_Auto_aux_mToKPoint_fst_castSucc
public import Theorems.hex_3c.hex_0b.Thm_Auto_aux_mToKPoint_snd_castSucc

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (j : Fin d)
    (z : RealVector (d + 1) × ℝ) (p : RealVector d) (q : ℝ) :
    aux_diagonalShift
      (mToKPoint (d + 1) (by omega) z (aux_fibreTranslate d j q p))
      j.castSucc q =
    mToKPoint (d + 1) (by omega) (z.1, z.2 - q) p := by
  have hsum := aux_coordinateSum_fibreTranslate d j q p
  apply Prod.ext <;> funext a
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · have hne : (Fin.last d) ≠ j.castSucc :=
        (Fin.ne_last_of_lt j.castSucc_lt_last).symm
      simp [aux_diagonalShift, hne, aux_mToKPoint_fst_last, hsum]; ring
    · by_cases haj : a = j
      · subst a
        simp [aux_diagonalShift, aux_mToKPoint_fst_castSucc, aux_fibreTranslate]; ring
      · have hne : a.castSucc ≠ j.castSucc := by
          intro h
          apply haj
          apply Fin.ext
          simpa using congrArg Fin.val h
        simp [aux_diagonalShift, hne, aux_mToKPoint_fst_castSucc, aux_fibreTranslate, haj]
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · have hne : (Fin.last d) ≠ j.castSucc :=
        (Fin.ne_last_of_lt j.castSucc_lt_last).symm
      simp [aux_diagonalShift, hne, aux_mToKPoint_snd_last, hsum]; ring
    · by_cases haj : a = j
      · subst a
        simp [aux_diagonalShift, aux_mToKPoint_snd_castSucc, aux_fibreTranslate]
      · have hne : a.castSucc ≠ j.castSucc := by
          intro h
          apply haj
          apply Fin.ext
          simpa using congrArg Fin.val h
        simp [aux_diagonalShift, hne, aux_mToKPoint_snd_castSucc, aux_fibreTranslate, haj]
end Auto
