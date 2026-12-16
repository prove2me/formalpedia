-- Prove2me | solution 1 for GlobalTheory.AdForm.TupEx.stepCh_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:21:53.316135+00:00
-- url     : https://prove2.me/submissions/8943eed2-bd5d-4dc9-9823-7798357153ad

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_b3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartsReadingStepZero
import Definitions.hex_d5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteOrderChartsMiddleSteps
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Definitions.hex_6e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLastStepTwistBasePoint
import Definitions.hex_97.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiCComp
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_f1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveCompactLevelInvariant
import Definitions.hex_b4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFamilyCharacterExponent
import Definitions.hex_96.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditions
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotTopPtOne
import Definitions.hex_62.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotUnderTwistPrime
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_dd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicUnitaryLiftOfChartBasePointStatement
import Definitions.hex_1d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelCharacterRepsOnAdelicUnitaryPointsStatement
import Definitions.hex_e5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastStepChartBasePointCarriesStdPointStatement
import Definitions.hex_31.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsStepPointOfChartBasePointStatement
import Definitions.hex_00.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTupleChainAdelicData
import Theorems.hex_0d.hex_e1.Thm_GlobalTheory_AdForm_TupEx_kStd_at_SQ
import Theorems.hex_0d.hex_48.Thm_GlobalTheory_AdForm_TupEx_kStd_pt
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_4c.hex_07.Thm_GlobalTheory_Mem_Col2_ChExM_exists_charts
import Theorems.hex_16.hex_6c.Thm_GlobalTheory_Mem_Col2_MemChart_exists_charts
import Theorems.hex_06.hex_91.Thm_GlobalTheory_Mem_Col2_MemChart_kStd_spec
import Theorems.hex_38.hex_6a.Thm_GlobalTheory_Mem_Col2_TC_ChTw_finite_chart
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.TupEx
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open GlobalTheory.Mem.Col2.MemChart
attribute [local instance] GlobalTheory.Mem.Col2.starE
set_option maxHeartbeats 2000000
namespace GlobalTheory.AdForm.TupEx
theorem _root_.solution {B : Base} {X : PreX B.toPre} (I : TC B X) (hI : I.Ok) (hP : TC.Pins B X) (l : I.Laws) (Z : TC.Later B (I.cols l))
    (u : B.Word) (a : I.ι) (i : ℕ) (h1 : 1 ≤ i) (h2 : i < B.R.m) : StepCh I l Z u a i := by
  classical
  have hPr := l.pr
  let Q : Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F)) := (I.Q a).image (fun P => P.under (𝓞 B.host.F))
  have hQ : ∀ v, v ∈ Q ↔ I.UnderQ a v := fun v => Finset.mem_image
  obtain ⟨k1, k2, k3⟩ := kStd_spec hPr u (B.R.N i)
  have hk : GlobalTheory.Mem.Col2.TC.ChTw.AdmK I u a i (fun _ : GlobalTheory.Mem.Col2.TC.ChTw.Chart I u a i => kStd X u (B.R.N i)) :=
    ⟨fun _ => k1, fun _ v hv _ _ => k2 v hv, fun _ => k3⟩
  obtain ⟨K, hK, hfin⟩ := GlobalTheory.Mem.Col2.ChExM.exists_charts I hI hP l Z u a Q i h2.le h1 h2 hQ _ hk
  haveI := GlobalTheory.Mem.Col2.TC.ChTw.finite_chart I l u a i
  exact ⟨GlobalTheory.Mem.Col2.TC.ChTw.Chart I u a i, Fintype.ofFinite _, badQ (I.rec7 l Z) Q, GlobalTheory.Mem.Col2.TC.ChTw.chartOf I u a i,
    fun _ => K, fun _ => kStd X u (B.R.N i), fun _ => hK, fun _ => hfin,
    fun _ _ => ⟨kStd_pt I hI u a i, fun P hP _ => kStd_at_SQ I hI u _ P hP⟩,
    fun _ v hv => hv.imp id (hQ v).1, fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ => rfl⟩
end GlobalTheory.AdForm.TupEx
