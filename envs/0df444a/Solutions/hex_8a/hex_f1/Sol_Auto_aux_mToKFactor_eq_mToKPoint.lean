-- Prove2me | solution 1 for Auto.aux_mToKFactor_eq_mToKPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:34:12.900914+00:00
-- url     : https://prove2.me/submissions/c60f32ab-6990-40f1-b25d-13d6e16c10b7

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (q : (RealVector (d + 1) × ℝ) × RealVector d) :
    aux_mToKFactor d q =
      mToKPoint (d + 1) (Nat.succ_le_succ (Nat.zero_le d)) q.1 q.2 := by
  let hk : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
  have hlast : lastIndex (d + 1) hk = Fin.last d := Fin.ext rfl
  apply Prod.ext <;> funext i
  all_goals
    by_cases hi : i = Fin.last d
    · subst i
      simp [aux_mToKFactor, aux_mToKAdd, aux_mToKJoinProduct, aux_mToKSumShear,
        aux_mToKReassociate, aux_mToKJoin, MeasurableEquiv.piFinSuccAbove_symm_apply,
        mToKPoint, hlast] <;> ring
    · have hi_lt : i.1 < d := by
        have hi_ne : i.1 ≠ d := by
          intro h
          apply hi
          apply Fin.ext
          exact h
        omega
      let j : Fin d := ⟨i.1, hi_lt⟩
      have hj : j.castSucc = i := Fin.ext rfl
      rw [← hj]
      have hj_ne_last : (j.castSucc : Fin (d + 1)) ≠ Fin.last d :=
        Fin.ne_last_of_lt j.castSucc_lt_last
      have hj_ne : (j.castSucc : Fin (d + 1)) ≠ lastIndex (d + 1) hk := by
        simp [hlast]
      have hj_cast : (⟨(j.castSucc : Fin (d + 1)).1, by
          have hlast_value : (lastIndex (d + 1) hk).1 = d := rfl
          omega⟩ : Fin ((d + 1) - 1)) = j := by
        apply Fin.ext
        rfl
      simp [aux_mToKFactor, aux_mToKAdd, aux_mToKJoinProduct, aux_mToKSumShear,
        aux_mToKReassociate, aux_mToKJoin, MeasurableEquiv.piFinSuccAbove_symm_apply,
        mToKPoint, hlast]
end Auto
