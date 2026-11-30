-- Prove2me | solution 1 for Formalism.BasicNotions.ParamsT.nW_40
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:11:02.428677+00:00
-- url     : https://prove2.me/submissions/6d2ffd2e-007a-464e-a65e-b9adbe0352ca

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
theorem _root_.solution {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) : 40 ≤ T.nWn := by
  have hf : 2 ≤ D.R.f := by
    have := D.R.ord_pos
    unfold Ranks.f Ranks.n; omega
  have hr : 6 ≤ D.R.r := by
    have h1 := D.R.two_le_m
    have h2 := D.R.m_add_three_le_k
    unfold Ranks.r; omega
  have h3 : 2 * 6 * (6 + 1) ≤ D.R.f * D.R.r * (D.R.r + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul hf hr) (by omega)
  exact le_trans (by norm_num) (le_trans h3 T.nW_lo.1)
end ParamsT
end Formalism.BasicNotions
