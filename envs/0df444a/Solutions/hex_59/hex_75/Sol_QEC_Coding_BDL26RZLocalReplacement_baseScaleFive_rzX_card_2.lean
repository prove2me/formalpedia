-- Prove2me | solution 2 for QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzX_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:11.664535+00:00
-- url     : https://prove2.me/submissions/c6504b6e-fef3-49d2-9cbd-4c080c879c0c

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
theorem solution :
    Fintype.card (RZX baseTannerSquarePresentation scaleFive) = 82 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
