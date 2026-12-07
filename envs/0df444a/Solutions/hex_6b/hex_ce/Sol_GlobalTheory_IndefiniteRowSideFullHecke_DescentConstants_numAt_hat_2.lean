-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants.numAt_hat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:19.738082+00:00
-- url     : https://prove2.me/submissions/39968bd3-47be-4a05-acdf-8458d12ac43c

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_80.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TableDegreeElevenProduct
import Definitions.hex_5a.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DescentConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
open Formalism.BasicNotions Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
theorem solution (j : ℕ) : (numAt Q j).hat = numAt Q j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
