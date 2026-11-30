-- Prove2me | solution 1 for Formalism.BasicNotions.ParamsT.order_ge_max_linear_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:01:34.723093+00:00
-- url     : https://prove2.me/submissions/94344d67-1403-4aa7-acf3-511b4151f699

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField LevelStarExponents
namespace Formalism.BasicNotions
namespace ParamsT
theorem _root_.solution {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    4 * T.Dp + 4 ≤ T.TO ∧ T.Dp ^ 2 ≤ T.TO :=
  ⟨le_trans (by omega) T.TO_40, le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) T.TO_11D2⟩
end ParamsT
end Formalism.BasicNotions
