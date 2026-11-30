-- Prove2me | solution 1 for P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_b_pos_d8c9f7f17efc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:47:54.597367+00:00
-- url     : https://prove2.me/submissions/19722f40-5158-474f-82d0-736f083ee203

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {D : D7} (L : SizeData₂ D) : 0 < L.sc.b' := by
  have hx0 : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  unfold Scale.b' Scale.a
  exact div_pos (mul_pos hx0 (Real.exp_pos _)) (Real.exp_pos _)
end Formalism.MainNotions.GlobalTheoryTheory.JDB
