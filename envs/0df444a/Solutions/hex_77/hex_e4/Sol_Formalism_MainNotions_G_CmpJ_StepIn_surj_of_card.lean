-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.StepIn.surj_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:44:55.902834+00:00
-- url     : https://prove2.me/submissions/d8e50b0f-52f6-4226-b31a-55e1305c9187

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_06.hex_5a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieWeak
import Definitions.hex_8a.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieDim
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_c1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpJMemSpan
import Theorems.hex_d4.hex_67.Thm_Formalism_MainNotions_G_CmpJ_StepIn_cmpJ_mem_span
import Theorems.hex_4c.hex_c8.Thm_Formalism_MainNotions_G_CmpJ_StepIn_cmpJ_li
import Theorems.hex_d7.hex_c6.Thm_Formalism_L2_G_Cmp_evG_sep
import Theorems.hex_4f.hex_5f.Thm_Formalism_L2_G_Cmp_ratFn_iff
import Theorems.hex_9a.hex_e8.Thm_Formalism_L2_G_Cmp_rat_mem
import Theorems.hex_d6.hex_89.Thm_Formalism_L2_G_mem_span_of_card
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
theorem _root_.solution [IsFractionRing G.O G.Kf] [Module.Finite G.O G.M] (e : D.what₂.LL →+* G.Kf) (H : ∀ β, S.Core e β)
    (hS : BlockRationalityField) (w : D.what₂.places.Pl) (hw : S.okW w) (hloc : S.ValIntJ e w)
    (hcard : Fintype.card (M.lat i).ι = Module.finrank G.O G.M) (Fn : G.Fn) (hFn : Fn ∈ G.M) (hrat : RatFn G e Fn) :
    ∃ x, S.cmpJ e x = Fn := by
  have h1 : Fn ∈ Submodule.span G.Kf (Set.range fun a => cmpJL e H hS ((M.lat i).b a)) :=
    mem_span_of_card G.M _ (cmpJ_li e H hS) (fun a => cmpJ_mem_span e H hS w hw hloc _) hcard Fn hFn
  have h2 : Fn ∈ Submodule.span G.Kf (Set.range (cmpJL e H hS).toAddMonoidHom) := by
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨a, rfl⟩
    exact ⟨_, rfl⟩
  exact rat_mem e (evG G) (cmpJL e H hS).toAddMonoidHom (evG_sep _) (fun a x => (cmpJL e H hS).map_smulₛₗ a x)
    (fun x => (ratFn_iff _ _ _).1 (cmpJ_rat e x)) h2 ((ratFn_iff _ _ _).1 hrat)
end Formalism.MainNotions.G.CmpJ.StepIn
