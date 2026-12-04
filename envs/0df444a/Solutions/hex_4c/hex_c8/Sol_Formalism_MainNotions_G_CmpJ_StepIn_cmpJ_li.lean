-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.StepIn.cmpJ_li
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:51:49.398775+00:00
-- url     : https://prove2.me/submissions/4e4bba04-3c02-4b6f-9ea6-24313bb62ac5

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_06.hex_5a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieWeak
import Definitions.hex_8a.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieDim
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_c1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpJMemSpan
import Theorems.hex_d7.hex_c6.Thm_Formalism_L2_G_Cmp_evG_sep
import Theorems.hex_ae.hex_a1.Thm_Formalism_L2_G_Cmp_li_of_rat
import Theorems.hex_4f.hex_5f.Thm_Formalism_L2_G_Cmp_ratFn_iff
import Theorems.hex_62.hex_b0.Thm_Formalism_MainNotions_G_CmpJ_StepIn_cmpJ_inj
import Theorems.hex_ca.hex_d0.Thm_Formalism_MainNotions_G_CmpJ_StepIn_cmpJ_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} {S : StepIn M i hi G}
open Formalism.MainNotions.G.CmpJ.StepIn
namespace Formalism.MainNotions.G.CmpJ.StepIn
theorem _root_.solution (e : D.what₂.LL →+* G.Kf) (H : ∀ β, S.Core e β) (hS : BlockRationalityField) :
    LinearIndependent G.Kf fun a => cmpJL e H hS ((M.lat i).b a) :=
  li_of_rat e (evG G) (cmpJL e H hS).toAddMonoidHom (evG_sep G) (fun a x => (cmpJL e H hS).map_smulₛₗ a x)
    (fun x => (ratFn_iff G e _).1 (cmpJ_rat e x)) (cmpJ_inj e H hS) _ (M.lat i).b.linearIndependent
end Formalism.MainNotions.G.CmpJ.StepIn
