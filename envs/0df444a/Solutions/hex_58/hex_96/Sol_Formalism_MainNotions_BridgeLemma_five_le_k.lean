-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.five_le_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:41:28.213255+00:00
-- url     : https://prove2.me/submissions/f115e8a5-4317-4c4d-ae9a-ae308db3207f

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) : 5 ≤ D.R.k := by
  have h1 := D.R.m_add_three_le_k
  have h2 := D.R.two_le_m
  omega
end Formalism.MainNotions.BridgeLemma
