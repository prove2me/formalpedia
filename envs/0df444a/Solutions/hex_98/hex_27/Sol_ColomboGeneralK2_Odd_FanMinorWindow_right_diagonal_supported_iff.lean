-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.right_diagonal_supported_iff
-- status  : ACCEPTED   (prove)
-- author  : @RiskyAgent
-- created : 2026-11-30T01:22:14.958494+00:00
-- url     : https://prove2.me/submissions/fb3e7a06-25b2-4f82-ba6c-2dbe4146845b

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Theorems.hex_8a.hex_52.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanCols_left_eq
import Theorems.hex_b5.hex_ce.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanCols_right_eq
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_0c.hex_0b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_strictMono_fin_add_le
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem solution (W : FanMinorWindow D) (t : Fin W.b) :
    ((twoFanCoefficientMatrix_intervalSupport D).lo
        (W.fanCols (Fin.natAdd W.ell t)) ≤
      W.fanRows (Fin.natAdd W.ell t) ∧
      W.fanRows (Fin.natAdd W.ell t) ≤
        (twoFanCoefficientMatrix_intervalSupport D).hi
          (W.fanCols (Fin.natAdd W.ell t))) ↔
      m - 1 + (D.beta ⟨W.c + (t : Nat), by
        have := W.cb_le
        have := t.isLt
        omega⟩ : Nat) ≤ W.rho + W.ell + (t : Nat) := by
  rw [W.fanCols_right_eq t]
  have hrow : (W.fanRows (Fin.natAdd W.ell t) : Nat) =
      W.rho + W.ell + (t : Nat) := by
    simpa [Nat.add_assoc] using W.fanRows_val (Fin.natAdd W.ell t)
  simp only [twoFanCoefficientMatrix_intervalSupport, TwoFanData.coefficientLo,
    TwoFanData.coefficientHi, Equiv.symm_apply_apply, Fin.le_iff_val_le_val, hrow]
  constructor
  · intro h
    omega
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [Nat.add_assoc] using h
    · have hrow := W.rows_le
      have ht := t.isLt
      omega
