-- Prove2me | solution 1 for Hodge1Core.susp_kn_base_odd_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:21:12.044158+00:00
-- url     : https://prove2.me/submissions/220187c9-51b5-4ef8-a98c-27cc8125250e

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (k : Nat) (hk : 2 ≤ k) :
    let n := 2 * k + 1
    let m := n * (n - 1) / 2
    (n - 1) + (m - 2 * n + 2) + (n - 1) = m := by
  dsimp only
  have hm : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
    have h1 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub, Nat.mul_comm (2 * k + 1) (2 * k), Nat.mul_assoc 2 k (2 * k + 1), Nat.mul_comm k (2 * k + 1)]
    rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hm]
  have hge : 2 * (2 * k + 1) ≤ (2 * k + 1) * k := by
    calc
      2 * (2 * k + 1) = (2 * k + 1) * 2 := Nat.mul_comm _ _
      _ ≤ (2 * k + 1) * k := Nat.mul_le_mul_left _ hk
  omega
