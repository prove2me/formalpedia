-- Prove2me | solution 1 for N4Code.linY3_true_implies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:19.245382+00:00
-- url     : https://prove2.me/submissions/33fa86b2-2324-43cd-93a5-38a2d33100c1

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_5d.hex_9e.Thm_N4Code_lin_dRow0_flip_true
import Theorems.hex_f0.hex_fb.Thm_N4Code_lin_dRow1_flip_true
import Theorems.hex_ee.hex_4e.Thm_N4Code_lin_dRow2_flip_true
import Theorems.hex_dc.hex_c2.Thm_N4Code_lin_dRow3_flip_true
import Theorems.hex_ef.hex_ae.Thm_N4Code_linear_w3_pos_of_true

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true)
    (hy : linY3 (linearCode n3 n5 n6) t y) :
    dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y =
        dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y ∧
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y ∧
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by
  let L := linearCode n3 n5 n6
  unfold linY3 gY3 at hy
  rcases hy with ⟨h1, h2, h3⟩
  change linP L (flipBit t y) = linO L (flipBit t y) at h1
  change linP L (flipBit t y) < linP L y at h2
  change linP L y = linO L y at h3
  have h0 := lin_dRow0_flip_true y t hcol ht
  have h1f := lin_dRow1_flip_true y t hcol ht
  have h2f := lin_dRow2_flip_true y t hcol ht
  have h3f := lin_dRow3_flip_true y t hcol ht
  have hw3pos : 1 ≤ w_i (linearCode n3 n5 n6) 3 y :=
    linear_w3_pos_of_true y t hcol ht
  have he1pos : 1 ≤ dRow L ⟨1, by decide⟩ y := by
    rw [linear_dRow1]
    omega
  have hw3pos : 1 ≤ w_i (linearCode n3 n5 n6) 3 y :=
    linear_w3_pos_of_true y t hcol ht
  have he1pos : 1 ≤ dRow L ⟨1, by decide⟩ y := by
    rw [linear_dRow1]
    omega
  have h0' : dRow L ⟨0, by decide⟩ (flipBit t y) = dRow L ⟨0, by decide⟩ y - 1 := by
    change dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y - 1
    omega
  have h1' : dRow L ⟨1, by decide⟩ (flipBit t y) = dRow L ⟨1, by decide⟩ y - 1 := by
    change dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y - 1
    omega
  have h2' : dRow L ⟨2, by decide⟩ (flipBit t y) = dRow L ⟨2, by decide⟩ y + 1 := h2f
  have h3' : dRow L ⟨3, by decide⟩ (flipBit t y) = dRow L ⟨3, by decide⟩ y + 1 := h3f
  have hPp : linP L (flipBit t y) =
      min (dRow L ⟨1, by decide⟩ y - 1) (dRow L ⟨2, by decide⟩ y + 1) := by
    unfold linP
    rw [h1', h2']
  have hOp : linO L (flipBit t y) =
      min (dRow L ⟨0, by decide⟩ y - 1) (dRow L ⟨3, by decide⟩ y + 1) := by
    unfold linO
    rw [h0', h3']
  have hP : linP L y = min (dRow L ⟨1, by decide⟩ y) (dRow L ⟨2, by decide⟩ y) := rfl
  have hO : linO L y = min (dRow L ⟨0, by decide⟩ y) (dRow L ⟨3, by decide⟩ y) := rfl
  have h12 : dRow L ⟨1, by decide⟩ y ≤ dRow L ⟨2, by decide⟩ y := by
    by_contra hn
    have h21 : dRow L ⟨2, by decide⟩ y < dRow L ⟨1, by decide⟩ y := by omega
    have hmin : min (dRow L ⟨1, by decide⟩ y - 1) (dRow L ⟨2, by decide⟩ y + 1) ≥
        dRow L ⟨2, by decide⟩ y := by
      apply le_min
      · omega
      · omega
    have hmin2 : min (dRow L ⟨1, by decide⟩ y) (dRow L ⟨2, by decide⟩ y) =
        dRow L ⟨2, by decide⟩ y := min_eq_right (le_of_lt h21)
    have h2' : min (dRow L ⟨1, by decide⟩ y - 1) (dRow L ⟨2, by decide⟩ y + 1) <
        dRow L ⟨2, by decide⟩ y := by
      rw [hPp, hP] at h2
      rwa [hmin2] at h2
    omega
  have h3' : dRow L ⟨1, by decide⟩ y =
      min (dRow L ⟨0, by decide⟩ y) (dRow L ⟨3, by decide⟩ y) := by
    have hh : min (dRow L ⟨1, by decide⟩ y) (dRow L ⟨2, by decide⟩ y) =
        min (dRow L ⟨0, by decide⟩ y) (dRow L ⟨3, by decide⟩ y) := by
      rw [← hP, ← hO]
      exact h3
    rw [min_eq_left h12] at hh
    exact hh
  have he0ge : dRow L ⟨1, by decide⟩ y ≤ dRow L ⟨0, by decide⟩ y :=
    (le_min_iff.mp (le_of_eq h3')).1
  have he3ge : dRow L ⟨1, by decide⟩ y ≤ dRow L ⟨3, by decide⟩ y :=
    (le_min_iff.mp (le_of_eq h3')).2
  have h1' : dRow L ⟨1, by decide⟩ y - 1 =
      min (dRow L ⟨0, by decide⟩ y - 1) (dRow L ⟨3, by decide⟩ y + 1) := by
    rw [hPp, hOp] at h1
    have hle1 : dRow L ⟨1, by omega⟩ y - 1 ≤
        dRow L ⟨2, by omega⟩ y + 1 := by omega
    rw [min_eq_left hle1] at h1
    exact h1
  have hcase : dRow L ⟨0, by decide⟩ y - 1 = dRow L ⟨1, by decide⟩ y - 1 ∨
      dRow L ⟨3, by decide⟩ y + 1 = dRow L ⟨1, by decide⟩ y - 1 := by
    by_cases hle : dRow L ⟨0, by decide⟩ y - 1 ≤ dRow L ⟨3, by decide⟩ y + 1
    · left
      rw [min_eq_left hle] at h1'
      omega
    · right
      rw [min_eq_right (le_of_not_ge hle)] at h1'
      omega
  have he0e1 : dRow L ⟨0, by decide⟩ y = dRow L ⟨1, by decide⟩ y := by
    rcases hcase with hc | hc
    · omega
    · omega
  constructor
  · exact he0e1
  · constructor
    · rw [he0e1]
      exact h12
    · rw [he0e1]
      exact he3ge
end N4Code
