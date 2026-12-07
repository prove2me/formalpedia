-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.Key.keyThree_of_locThree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:30:32.081824+00:00
-- url     : https://prove2.me/submissions/33b6bdbf-2629-4d37-b0b8-e721ecee17c8

import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_5f.hex_f0.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ActsOfReads
import Theorems.hex_c1.hex_86.Thm_PositivityTheory_ThKEnd_Cusp_Key_wh_sub
import Theorems.hex_22.hex_7d.Thm_PositivityTheory_ThKEnd_Cusp_Key_locV
import Theorems.hex_a6.hex_2c.Thm_P2M_PositivityTheory_ThKEnd_Cusp_Key_locV__88b012bcaada
import Theorems.hex_14.hex_1f.Thm_PositivityTheory_ThKEnd_Cusp_Key_three
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_37.hex_e7.Thm_PositivityTheory_KCo_section_statement
import Theorems.hex_59.hex_60.Thm_PositivityTheory_ThKF_L2_skew
import Theorems.hex_91.hex_62.Thm_PositivityTheory_ThKF_detW
import Theorems.hex_81.hex_d8.Thm_PositivityTheory_ThKG_pairV
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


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
namespace PositivityTheory.ThKEnd.Cusp.Key
theorem _root_.solution (hB : ThetaBasic) (hK : KDecay) (hA : IAut) (hL : LocThree) (hP : Places) : KeyThree := by
  rintro F E _ _ _ _ _ σ B a a' G X om om' hT j u u' hu χ Λ hχ hΛ _ ⟨Φ, hΦ, Φ', hΦ', rfl⟩ g
  obtain ⟨v, ⟨t⟩, h1, h2⟩ := ((frequently_cofinite_iff_infinite.2 (hP F E σ hT.base.cm).2.2.2).and_eventually
    ((locV hB hK hA hT hΦ).and (locV' hB hK hA hT hΦ'))).exists
  obtain ⟨ι, S, -, a1, a2, a3⟩ := h1 t
  obtain ⟨ι', S', -, b1, b2, b3⟩ := h2 t
  obtain ⟨⟨sec, h⟩, -⟩ := section_statement F E σ hT.base.cm v t
  have hd := PositivityTheory.ThKF.detW (PositivityTheory.ThKG.pairV hT)
  have hσ := GlobalTheory.SiegelSet.sigma_sigma hT.base.cm
  rw [← a3, ← b3, wh_sub hΛ (a2.aut _ a1) (b2.aut _ b1), three hL h hd hT.geo.hW.skew hσ hu hχ hΛ a2 a1,
    three hL h hd hT.geo.hW.skew hσ hu hχ hΛ b2 b1, sub_self]
end PositivityTheory.ThKEnd.Cusp.Key
