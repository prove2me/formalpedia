-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCard.finrank_M_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:01:48.70099+00:00
-- url     : https://prove2.me/submissions/ba56e378-fe5c-43ca-afca-6f134301ae38

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Theorems.hex_04.hex_2f.Thm_Formalism_MainNotions_G_CmpJ_PCard_finrank_M_sigma
import Theorems.hex_e7.hex_10.Thm_Formalism_MainNotions_G_CmpJ_PCard_card_eq_finrank
import Theorems.hex_d5.hex_e1.Thm_Formalism_MainNotions_G_CmpJ_PCard_cmpt_mem
import Theorems.hex_3c.hex_88.Thm_Formalism_MainNotions_G_CmpJ_PCard_finrank_Fi
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
namespace Formalism.MainNotions.G.CmpJ.PCard
theorem _root_.solution [IsFractionRing G.O G.Kf] [Module.Finite G.O G.M] (S : StepIn M i hi G) (hR : ChartRankGe S) :
    finrank G.O G.M ≤ Fintype.card (M.lat i).ι := by
  rw [card_eq_finrank, finrank_Fi S, finrank_M_sigma G S.cmpt S.eC (chs S) (cmpt_mem S)]
  exact Finset.sum_le_sum fun β _ => hR β
end Formalism.MainNotions.G.CmpJ.PCard
