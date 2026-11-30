-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants.strong_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:00.124129+00:00
-- url     : https://prove2.me/submissions/f4c04967-e7d6-41b7-afa9-91a53b7c3d56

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
namespace GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
theorem _root_.solution {δ e A PP K fk b : ℝ} (hδ : 0 ≤ δ) (hδe : δ ≤ e) (hA : 0 ≤ A) (h16 : 16 * A ≤ PP)
    (hK : K ≤ 32 * fk * b) (hfk : 0 ≤ fk) (hb : 0 ≤ b) (h : 385 * PP * fk * e ≤ 1) :
    24 * δ * A * K ≤ b / 8 := by
  have h1 : 24 * δ * A * K ≤ 24 * δ * A * (32 * fk * b) := mul_le_mul_of_nonneg_left hK (by positivity)
  have h2 : δ * (16 * A) * fk ≤ e * PP * fk :=
    mul_le_mul_of_nonneg_right (mul_le_mul hδe h16 (by positivity) (hδ.trans hδe)) hfk
  have h3 : δ * A * fk ≤ 1 / 6144 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h3 hb]
end GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
