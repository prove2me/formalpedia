-- Prove2me | solution 1 for LangtonsAnt.lin_upd_sub
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:31.569344+00:00
-- url     : https://prove2.me/submissions/090fb181-3462-459d-b078-b284867a034e

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
import Theorems.hex_98.hex_16.Thm_LangtonsAnt_kd_nsmul_add
import Theorems.hex_4a.hex_cc.Thm_LangtonsAnt_lin_upd

open LangtonsAnt in
theorem solution (ν : Nat → Nat) (i₀ j : Nat) (hj : j ≤ ν i₀) (vs : List Cell) (m : Nat) :
    lin (upd ν i₀ (ν i₀ - j)) m vs + Cell.nsmul j (vecOf m vs i₀) = lin ν m vs := by
  have h := lin_upd ν i₀ (ν i₀ - j) vs m
  have e : Cell.nsmul (ν i₀) (vecOf m vs i₀)
      = Cell.nsmul (ν i₀ - j) (vecOf m vs i₀) + Cell.nsmul j (vecOf m vs i₀) := by
    rw [← kd_nsmul_add]
    congr 1
    omega
  rw [e] at h
  have hx := congrArg Cell.x h
  have hy := congrArg Cell.y h
  simp only [Cell.add_x, Cell.add_y] at hx hy
  apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
