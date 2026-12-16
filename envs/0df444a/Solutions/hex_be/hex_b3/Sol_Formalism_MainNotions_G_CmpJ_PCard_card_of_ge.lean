-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCard.card_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:31:53.876944+00:00
-- url     : https://prove2.me/submissions/7d182b01-e30e-4f8e-a06b-4bcd1b94cd41

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Theorems.hex_db.hex_97.Thm_Formalism_MainNotions_G_CmpJ_PCard_card_le
import Theorems.hex_b6.hex_74.Thm_Formalism_MainNotions_G_CmpJ_PCard_finrank_M_le
import Theorems.hex_42.hex_81.Thm_Formalism_GM_ArithmeticProgressionDivisibility_card_le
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
theorem _root_.solution [IsFractionRing G.O G.Kf] [Module.Finite G.O G.M] (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf)
    (H : ∀ β, S.Core e β) (hS : BlockRationalityField) (w : D.what₂.places.Pl) (hw : S.okW w) (hloc : S.ValIntJ e w) (hR : ChartRankGe S) :
    Fintype.card (M.lat i).ι = finrank G.O G.M :=
  le_antisymm (card_le S e H hS w hw hloc) (finrank_M_le S hR)
end Formalism.MainNotions.G.CmpJ.PCard
