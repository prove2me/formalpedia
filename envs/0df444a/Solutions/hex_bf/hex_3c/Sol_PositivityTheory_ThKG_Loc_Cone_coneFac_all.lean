-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.coneFac_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:55:11.31589+00:00
-- url     : https://prove2.me/submissions/23071a39-bf4d-41e8-9372-bacf84f0f892

import Definitions.hex_34.hex_c4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ConeFactorisationOfCodimensionTwo
import Definitions.hex_1e.hex_05.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_KAtCompact
import Definitions.hex_61.hex_cb.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FinSpan
import Definitions.hex_4a.hex_26.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealId0
import Definitions.hex_b7.hex_f0.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubMain
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Definitions.hex_37.hex_10.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_VacShiftOf
import Theorems.hex_53.hex_48.Thm_PositivityTheory_ThKG_Loc_Cone_vacShift_of
import Theorems.hex_9e.hex_ae.Thm_PositivityTheory_ThKG_Loc_Cone_finM_of
import Theorems.hex_53.hex_36.Thm_P2M_PositivityTheory_ThKG_Loc_Cone_Id_idealId__1d97e18e2d41
import Theorems.hex_3e.hex_19.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_finCone2_of
import Theorems.hex_b8.hex_59.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_schSpan
import Theorems.hex_e1.hex_1d.Thm_PositivityTheory_ThKG_Loc_Cone_Id_idealId0
import Theorems.hex_ed.hex_ce.Thm_PositivityTheory_ThKG_Loc_Cone_coneFacB_of
import Theorems.hex_a2.hex_fc.Thm_PositivityTheory_ThKG_Loc_Cone_coneFactorisation_of_codimension_two
import Theorems.hex_4e.hex_d1.Thm_PositivityTheory_ThKG_Loc_Cone_coneIntegralFactorisation_of
import Theorems.hex_c5.hex_51.Thm_PositivityTheory_ThKG_Loc_Cone_ideleFub
import Theorems.hex_24.hex_85.Thm_PositivityTheory_ThKG_Loc_Cone_kFub_of
import Theorems.hex_fe.hex_76.Thm_PositivityTheory_ThKG_Loc_Cone_pureFac_of
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution (hA : ActsEx) (hSt : StabEx) (hO : ArchOp) (hU : ArchUniq) (hPS : PositivityTheory.Mix.PureSt) (hAr : ArchCone) (v : VacFixX) :
    PositivityTheory.ThKEnd.Comp.ConeIntegralFactorisation ∧ ConeFacA ∧ ConeFacB := by
  have f := Fin.finCone2_of ideleFub Id.idealId0 hSt
  have p := pureFac_of hA hO hU v (vacShift_of f) hPS
  have a := coneIntegralFactorisation_of hA ideleFub (kFub_of hSt) v (vacShift_of f) hAr (finM_of f) p Fin.schSpan Id.idealId'
  exact ⟨a, coneFactorisation_of_codimension_two a, coneFacB_of hA ideleFub (kFub_of hSt) v (vacShift_of f) hAr (finM_of f) p Fin.schSpan Id.idealId'⟩
end PositivityTheory.ThKG.Loc.Cone
