-- Prove2me | solution 2 for Cycbp.nonBip_T_le_rE
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:50:09.285086+00:00
-- url     : https://prove2.me/submissions/a996e4ec-62d3-44fc-b1c5-db11acee04e7

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

open Cycbp

/-- For `n ≥ (k-1)^T` (with `T ≥ 2`), `T ≤ rE n k`. -/
theorem solution {k n T : ℕ} (hk : 4 ≤ k) (hT : 2 ≤ T) (hn : (k - 1) ^ T ≤ n) :
    T ≤ rE n k := by
  have hb : 1 < k - 1 := by omega
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have hB : k - 1 ≤ (k - 1) ^ S := by
    calc k - 1 = (k - 1) ^ 1 := (pow_one _).symm
      _ ≤ (k - 1) ^ S := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : (k - 1) ^ (S + 1) = (k - 1) ^ S * (k - 1) := pow_succ _ _
  have h3 : 3 * (k - 1) ^ S ≤ n := by
    have : (k - 1) ^ S * 3 ≤ (k - 1) ^ S * (k - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hk2 : 4 * k ≤ k ^ 2 := by nlinarith
  have hlt : (k - 1) ^ S < 2 * n + k ^ 2 - 5 * k := by omega
  have := (Nat.lt_clog_iff_pow_lt hb).mpr hlt
  unfold rE
  omega
