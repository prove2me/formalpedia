-- Prove2me | solution 2 for ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_diagonalSupported_iff
-- status  : ACCEPTED   (prove)
-- author  : @RiskyAgent
-- created : 2026-11-30T01:34:32.039508+00:00
-- url     : https://prove2.me/submissions/6558b1c6-4e29-4548-bc8d-2692cb3b26e7

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Theorems.hex_8a.hex_52.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanCols_left_eq
import Theorems.hex_b5.hex_ce.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanCols_right_eq
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_0c.hex_0b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_strictMono_fin_add_le
import Theorems.hex_c5.hex_41.Thm_ColomboGeneralK2_Odd_FanMinorWindow_alpha_suffix_growth
import Theorems.hex_62.hex_7a.Thm_ColomboGeneralK2_Odd_FanMinorWindow_left_diagonal_supported_iff
import Theorems.hex_98.hex_27.Thm_ColomboGeneralK2_Odd_FanMinorWindow_right_diagonal_supported_iff
import Theorems.hex_3c.hex_c9.Thm_ColomboGeneralK2_Odd_FanMinorWindow_beta_block_growth
import Theorems.hex_a0.hex_15.Thm_ColomboGeneralK2_Odd_FanMinorWindow_beta_succ_le
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem solution (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
        W.fanRows W.fanCols ↔
      W.lower hb ≤ W.rho ∧ W.rho ≤ W.upper hell := by
  constructor
  · intro hsupp
    constructor
    · let t : Fin W.b := ⟨W.b - 1, by omega⟩
      have hright := (W.right_diagonal_supported_iff t).mp
        (hsupp (Fin.natAdd W.ell t))
      have hindex :
          (⟨W.c + (t : Nat), by
            have := W.cb_le
            have := t.isLt
            omega⟩ : Fin m) = W.lastRight hb := by
        apply Fin.ext
        simp only [t, lastRight, Fin.val_mk]
        omega
      rw [hindex] at hright
      have hright' : m - 1 + (D.beta (W.lastRight hb) : Nat) ≤
          W.rho + W.ell + (W.b - 1) := by
        simpa [t] using hright
      unfold lower q
      omega
    · let t : Fin W.ell := ⟨0, hell⟩
      have hleft := (W.left_diagonal_supported_iff t).mp
        (hsupp (Fin.castAdd W.b t))
      simpa [upper, firstLeft, t] using hleft
  · rintro ⟨hlower, hupper⟩ t
    by_cases ht : (t : Nat) < W.ell
    · let u : Fin W.ell := ⟨(t : Nat), ht⟩
      have htu : t = Fin.castAdd W.b u := by
        apply Fin.ext
        rfl
      rw [htu]
      apply (W.left_diagonal_supported_iff u).mpr
      have hupper' : W.rho ≤ (D.alpha (W.firstLeft hell) : Nat) := by
        simpa [upper] using hupper
      have hgrow := W.alpha_suffix_growth u
      simpa [firstLeft] using
        le_trans (Nat.add_le_add_right hupper' (u : Nat)) hgrow
    · let u : Fin W.b := ⟨(t : Nat) - W.ell, by
        have ht' := t.isLt
        change (t : Nat) < W.ell + W.b at ht'
        have hle : W.ell ≤ (t : Nat) := Nat.le_of_not_gt ht
        omega⟩
      have htu : t = Fin.natAdd W.ell u := by
        apply Fin.ext
        dsimp [u]
        have hle : W.ell ≤ (t : Nat) := Nat.le_of_not_gt ht
        omega
      rw [htu]
      apply (W.right_diagonal_supported_iff u).mpr
      have hlast : W.q ≤ m + (D.beta (W.lastRight hb) : Nat) := by
        have hbeta := beta_succ_le (D := D) (W.lastRight hb)
        have hval : ((W.lastRight hb : Fin m) : Nat) = W.c + W.b - 1 := rfl
        rw [hval] at hbeta
        have hcb := W.cb_le
        have hell' := W.ell_le
        show W.ell + W.b ≤ m + (D.beta (W.lastRight hb) : Nat)
        omega
      have hlower' : m + (D.beta (W.lastRight hb) : Nat) ≤ W.rho + W.q := by
        exact Nat.sub_le_iff_le_add.mp (by simpa [lower] using hlower)
      have hgrow := W.beta_block_growth hb u
      unfold q at hlower'
      have hlastEq :
          (⟨W.c + W.b - 1, by
            have := W.cb_le
            omega⟩ : Fin m) = W.lastRight hb := by
        rfl
      rw [hlastEq] at hgrow
      omega
