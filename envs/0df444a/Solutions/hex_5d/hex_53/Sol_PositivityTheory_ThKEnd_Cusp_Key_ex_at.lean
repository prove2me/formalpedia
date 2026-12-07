-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.Key.ex_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:56:48.936165+00:00
-- url     : https://prove2.me/submissions/4ee0ceb0-1094-4236-8eac-3e6aeb2e19b4

import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_5f.hex_f0.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ActsOfReads
import Theorems.hex_aa.hex_01.Thm_PositivityTheory_ThKEnd_Cusp_Key_uJ
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_80.hex_c9.Thm_P2M_PositivityTheory_KCo_incM_map__c3918b7a052d
import Theorems.hex_51.hex_9e.Thm_PositivityTheory_KCo_IsSec_exists_ug
import Theorems.hex_12.hex_94.Thm_PositivityTheory_KCo_incM_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.Key
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SplitFlip PositivityTheory.KCo
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d j : ℕ}
  {W : Spc F E d} {v : Pl F} {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}
variable (h : IsSec σ t sec)
include h
variable (hd : W.J.det ≠ 0)
include hd
variable (hJ : ∀ a b, σ (W.J b a) = -W.J a b)
include hJ
namespace PositivityTheory.ThKEnd.Cusp.Key
theorem _root_.solution (g₀ : GL (Fin d) (Fv F v)) : ∃ g ∈ UAt σ W (evFin F v), cp t g = g₀ := by
  obtain ⟨g, h1, h2⟩ := h.exists_ug (J := incM F W.J) (ε := -1) (Matrix.ext fun a b => by
    rw [incM_map' h, incM_map h, neg_smul, one_smul, hJ, map_neg]; rfl) (uJ h hd) g₀
  exact ⟨g, h1, Units.ext h2⟩
end PositivityTheory.ThKEnd.Cusp.Key
