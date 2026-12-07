-- Prove2me | solution 2 for QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzQ_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:20.195888+00:00
-- url     : https://prove2.me/submissions/23b57629-9427-46a5-898f-c3cae0410d69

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
