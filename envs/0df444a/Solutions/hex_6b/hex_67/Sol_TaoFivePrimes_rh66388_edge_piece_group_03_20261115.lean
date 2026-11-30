-- Prove2me | solution 1 for TaoFivePrimes.rh66388_edge_piece_group_03_20261115
-- status  : ACCEPTED   (prove)
-- author  : @abcdefg
-- created : 2026-11-14T19:56:15.114655+00:00
-- url     : https://prove2.me/submissions/3ebaf181-eff2-4230-bd46-1aa10b2f8709

import Mathlib.Tactic
import Definitions.hex_3a.hex_ab.Def_row23_rh_supp_RH66388EdgePieceTransfer
import Definitions.hex_77.hex_33.Def_row23_rh_supp_RH66388EdgePiece15
import Definitions.hex_98.hex_aa.Def_row23_rh_supp_RH66388EdgePiece16
import Definitions.hex_a3.hex_c5.Def_row23_rh_supp_RH66388EdgePiece17
import Definitions.hex_fb.hex_c7.Def_row23_rh_supp_RH66388EdgePiece18
import Definitions.hex_40.hex_61.Def_row23_rh_supp_RH66388EdgePiece19
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
theorem solution (j : ℕ) (hlo : 15 ≤ j) (hhi : j < 20) : H11K.pieceJ RH66388Edge.withBoxes j = true := by
  apply RH66388Edge.pieceJ_of_checked j (by omega)
  interval_cases j
  · exact RH66388Edge.piece15_checked
  · exact RH66388Edge.piece16_checked
  · exact RH66388Edge.piece17_checked
  · exact RH66388Edge.piece18_checked
  · exact RH66388Edge.piece19_checked
