-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.StepIn.embN_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:23:01.765283+00:00
-- url     : https://prove2.me/submissions/56340046-393e-4781-bcd1-8d5d6bc3a353

import Definitions.hex_f2.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpGlMemMIff
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_aa.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_BlockRationalityField
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Theorems.hex_04.hex_c0.Thm_Formalism_MainNotions_G_CmpJ_StepIn_kTw_ne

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
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P) {p : ℕ}
attribute [instance] StepIn.fin
open Formalism.MainNotions.G.CmpJ.StepIn
variable {M} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} (S : StepIn M i hi G)
namespace Formalism.MainNotions.G.CmpJ.StepIn
theorem _root_.solution (x : (M.lat i).V) (h : ∀ β, S.embN β x = 0) : x = 0 := by
  apply M.emb_inj i
  rw [map_zero]
  funext c y
  have h0 : S.kTw (S.chOf c) • nrm (S.tw (S.chOf c)) (S.K (S.chOf c)).y (S.raw (S.chOf c) x) = 0 := h (S.chOf c)
  have h1 : nrm (S.tw (S.chOf c)) (S.K (S.chOf c)).y (S.raw (S.chOf c) x) = 0 :=
    (smul_eq_zero.1 h0).resolve_left (S.kTw_ne _)
  have h2 : S.raw (S.chOf c) x = 0 := by
    apply (nrm (S.tw (S.chOf c)) (S.K (S.chOf c)).y).injective
    rw [h1, map_zero]
  have h3 := congrFun (congrFun h2 ⟨c, rfl⟩) (S.eY y)
  unfold raw at h3
  rwa [Equiv.symm_apply_apply] at h3
end Formalism.MainNotions.G.CmpJ.StepIn
