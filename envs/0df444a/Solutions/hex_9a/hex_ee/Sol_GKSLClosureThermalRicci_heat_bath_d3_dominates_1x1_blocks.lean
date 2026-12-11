-- Prove2me | solution 1 for GKSLClosureThermalRicci.heat_bath_d3_dominates_1x1_blocks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:04:54.368955+00:00
-- url     : https://prove2.me/submissions/1a4ce63f-169b-4690-b4f7-1b47cb60cff6

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0
import Theorems.hex_08.hex_cd.Thm_GKSLClosureThermalRicci_S_hb_pos

open GKSLClosureThermalRicci

theorem solution (p0 p1 p2 : Int)
    (hp0 : 0 < p0) (hp1 : 0 < p1) (hp2 : 0 < p2) :
    ((p0 + p1 + 3 * p2) * D_hb p0 p1 p2 - N_hb p0 p1 p2 = 2 * (p0 + p2) * S_hb p0 p1 p2) ∧
    (N_hb p0 p1 p2 < (p0 + p1 + 3 * p2) * D_hb p0 p1 p2) := by
  have heq : (p0 + p1 + 3 * p2) * D_hb p0 p1 p2 - N_hb p0 p1 p2 = 2 * (p0 + p2) * S_hb p0 p1 p2 := by
    simp only [N_hb, D_hb, S_hb]; grind
  have hS : 0 < S_hb p0 p1 p2 := S_hb_pos p0 p1 p2 hp0 hp1 hp2
  have hpos : 0 < 2 * (p0 + p2) * S_hb p0 p1 p2 := Int.mul_pos (by omega) hS
  exact ⟨heq, by omega⟩
