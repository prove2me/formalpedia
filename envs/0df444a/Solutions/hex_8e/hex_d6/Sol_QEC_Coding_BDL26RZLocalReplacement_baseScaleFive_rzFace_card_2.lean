-- Prove2me | solution 2 for QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzFace_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:00:11.13709+00:00
-- url     : https://prove2.me/submissions/c8de8869-deff-48eb-b39c-0724a3491cda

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
    Fintype.card (RZFace baseTannerSquarePresentation scaleFive) = 280 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
