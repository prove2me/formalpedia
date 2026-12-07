-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.vac_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:43:14.123983+00:00
-- url     : https://prove2.me/submissions/5853dd51-9780-415e-a583-3c12b77eb5cf

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_38.hex_bf.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PsiUnrOfNotLe
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_df.hex_4b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_LmOfLinBar
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Definitions.hex_68.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_VacIntZ
import Theorems.hex_96.hex_7b.Thm_PositivityTheory_ThKEnd_Cusp_vac_val
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_90.hex_30.Thm_GlobalTheory_BaseGoodPlace_psiUnr_of_not_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_64.hex_e0.Thm_PositivityTheory_KCo_Near_symm
import Theorems.hex_e4.hex_e1.Thm_PositivityTheory_KCo_Near_trans
import Theorems.hex_c7.hex_e6.Thm_PositivityTheory_Mix_psiUnr_of_not_le
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.KCo Matrix
open PositivityTheory.Mix (psiUnr_of_not_le)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution {n d : ℕ} {v : Pl F} (Y : Matrix (Fin n) (Fin d) (Fv F v)) :
    Set.indicator {x : Fin n × Fin d → Fv F v | ∀ i, x i ∈ v.adicCompletionIntegers F} (1 : (Fin n × Fin d → Fv F v) → ℂ) (ofM Y) =
      oneO (Fv F v) n d Y := by
  by_cases hY : ∀ a b, ValuativeRel.valuation (Fv F v) (Y a b) ≤ 1
  · exact (Set.indicator_of_mem (show ofM Y ∈ {x : Fin n × Fin d → Fv F v | ∀ i, x i ∈ v.adicCompletionIntegers F} from
      fun p => (vac_val _).1 (hY p.1 p.2)) _).trans (Set.indicator_of_mem
        (show Y ∈ {Y : Matrix (Fin n) (Fin d) (Fv F v) | ∀ a b, ValuativeRel.valuation (Fv F v) (Y a b) ≤ 1} from hY)
        (1 : Matrix (Fin n) (Fin d) (Fv F v) → ℂ)).symm
  · exact (Set.indicator_of_notMem (show ofM Y ∉ {x : Fin n × Fin d → Fv F v | ∀ i, x i ∈ v.adicCompletionIntegers F} from
      fun e => hY fun a b => (vac_val _).2 (e (a, b))) _).trans (Set.indicator_of_notMem
        (show Y ∉ {Y : Matrix (Fin n) (Fin d) (Fv F v) | ∀ a b, ValuativeRel.valuation (Fv F v) (Y a b) ≤ 1} from hY)
        (1 : Matrix (Fin n) (Fin d) (Fv F v) → ℂ)).symm
end PositivityTheory.ThKEnd.Cusp
