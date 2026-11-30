-- Prove2me | solution 1 for TaoFivePrimes.rh66388_edge_pieces_checked_20261114
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T02:09:17.145025+00:00
-- url     : https://prove2.me/submissions/36392a67-c5b0-4072-97aa-5dd2137f29cc

import Definitions.hex_18.hex_3b.Def_row23_rh_supp_RH66388EdgeFullCandidate
import Theorems.hex_5e.hex_fe.Thm_TaoFivePrimes_rh66388_edge_piece_group_00_20261115
import Theorems.hex_91.hex_cb.Thm_TaoFivePrimes_rh66388_edge_piece_group_01_20261115
import Theorems.hex_a7.hex_19.Thm_TaoFivePrimes_rh66388_edge_piece_group_02_20261115
import Theorems.hex_6b.hex_67.Thm_TaoFivePrimes_rh66388_edge_piece_group_03_20261115
import Theorems.hex_8f.hex_d9.Thm_TaoFivePrimes_rh66388_edge_piece_group_04_20261115
import Theorems.hex_64.hex_90.Thm_TaoFivePrimes_rh66388_edge_piece_group_05_20261115
import Theorems.hex_3e.hex_5c.Thm_TaoFivePrimes_rh66388_edge_piece_group_06_20261115
import Theorems.hex_a2.hex_d1.Thm_TaoFivePrimes_rh66388_edge_piece_group_07_20261115
import Theorems.hex_7d.hex_74.Thm_TaoFivePrimes_rh66388_edge_piece_group_08_20261115

set_option maxRecDepth 100000

/-- The encoded horizontal contour at height 66388 has exactly 41 interval pieces. -/
theorem rh66388_edge_piece_count : RH66388Edge.withBoxes.m = 41 := by decide +kernel

theorem solution (j : ℕ) (hj : j < RH66388Edge.withBoxes.m) :
    H11K.pieceJ RH66388Edge.withBoxes j = true := by
  rw [rh66388_edge_piece_count] at hj
  by_cases h0 : j < 5
  · exact TaoFivePrimes.rh66388_edge_piece_group_00_20261115 j (by omega) h0
  by_cases h1 : j < 10
  · exact TaoFivePrimes.rh66388_edge_piece_group_01_20261115 j (by omega) h1
  by_cases h2 : j < 15
  · exact TaoFivePrimes.rh66388_edge_piece_group_02_20261115 j (by omega) h2
  by_cases h3 : j < 20
  · exact TaoFivePrimes.rh66388_edge_piece_group_03_20261115 j (by omega) h3
  by_cases h4 : j < 25
  · exact TaoFivePrimes.rh66388_edge_piece_group_04_20261115 j (by omega) h4
  by_cases h5 : j < 30
  · exact TaoFivePrimes.rh66388_edge_piece_group_05_20261115 j (by omega) h5
  by_cases h6 : j < 35
  · exact TaoFivePrimes.rh66388_edge_piece_group_06_20261115 j (by omega) h6
  by_cases h7 : j < 40
  · exact TaoFivePrimes.rh66388_edge_piece_group_07_20261115 j (by omega) h7
  exact TaoFivePrimes.rh66388_edge_piece_group_08_20261115 j (by omega) hj
