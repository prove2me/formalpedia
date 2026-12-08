-- Prove2me | solution 3 for QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzQ_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:27.400518+00:00
-- url     : https://prove2.me/submissions/1d66ed0d-63d6-4c2f-8034-ba3b1f86106d

import Definitions.hex_a5.hex_55.Def_QEC_Coding_FiniteAlternatingConstruction_LocalRegularity
import Definitions.hex_ff.hex_4c.Def_QEC_Coding_FiniteAlternatingConstruction_RZLocalReplacement
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26RZLocalReplacement
open BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity
attribute [instance] baseScaleFiveRzXFintype baseScaleFiveRzQFintype
  baseScaleFiveRzZFintype baseScaleFiveRzFaceFintype
set_option maxRecDepth 10000
theorem solution :
    Fintype.card (RZQ baseTannerSquarePresentation scaleFive) = 140 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Fintype.card; try unfold RZQ; try unfold baseTannerSquarePresentation; first | rfl | omega | ring | norm_num | simp_all | grind)
