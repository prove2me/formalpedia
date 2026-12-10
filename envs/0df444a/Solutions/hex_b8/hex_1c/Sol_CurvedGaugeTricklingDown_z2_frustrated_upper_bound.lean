-- Prove2me | solution 1 for CurvedGaugeTricklingDown.z2_frustrated_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:06:17.822612+00:00
-- url     : https://prove2.me/submissions/7bb22a0b-8010-45aa-8216-950c88ed24fe

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE
import Theorems.hex_fc.hex_16.Thm_CurvedGaugeTricklingDown_z2_frustrated_upper_factorization

open CurvedGaugeTricklingDown

theorem solution (D nu lam : Int) (hlam : lam + D > 0)
    (hineq : (D + nu) * lam * lam + D * D * lam - D * D * nu ≤ 0) :
    (D + nu) * lam ≤ D * nu := by
  have hfac := z2_frustrated_upper_factorization D nu lam
  have hprod : (lam + D) * ((D + nu) * lam - D * nu) ≤ 0 := by omega
  if hle : (D + nu) * lam ≤ D * nu then
    exact hle
  else
    have hpos : (D + nu) * lam - D * nu > 0 := by omega
    have hmul : (lam + D) * ((D + nu) * lam - D * nu) > 0 := Int.mul_pos hlam hpos
    omega
