-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TopBase.topBase_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:51:28.879486+00:00
-- url     : https://prove2.me/submissions/eed9be92-7d97-4e0e-bd9b-6840b65800d0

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
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameOnBaseCharacter
import Definitions.hex_ed.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentVacuumHyperspecialDictionary
import Definitions.hex_76.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnPeriodLatticeVacuumSmooth
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_96.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditions
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotTopPtOne
import Definitions.hex_62.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotUnderTwistPrime
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_77.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastStepChartBasePointCarriesStdPoint
import Theorems.hex_10.hex_2b.Thm_GlobalTheory_Mem_Col2_TopBase_sel_under_of_mem_QE
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_5b.hex_de.Thm_Formalism_HermitianLattices_WeilRepresentation_CocycleEighthPower_t_odd
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_6d.hex_3a.Thm_Formalism_L2_Col_plUnder_vGs
import Theorems.hex_3c.hex_37.Thm_Formalism_L2_Col_rll_over_cases
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_07.hex_dc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SublevelSplitting_IsAdReps_pos
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2d.hex_a9.Thm_GlobalTheory_Mem_Col2_ChEx_T_notMem_qv
import Theorems.hex_b8.hex_8c.Thm_GlobalTheory_Mem_Col2_ColIn_mem_SQ
import Theorems.hex_f3.hex_bd.Thm_GlobalTheory_Mem_Col2_TopPtModel_adAt_of_prV
import Theorems.hex_6d.hex_32.Thm_GlobalTheory_Mem_Col2_TopPtModel_topPt_base
import Theorems.hex_9b.hex_aa.Thm_GlobalTheory_Mem_Col2_TwistPrimes_twist_primes_away
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TopBase
namespace GlobalTheory.Mem.Col2.TopBase
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι) {C : Type} (chOf : (I.stp u a B.R.m).Cl → C) (Lb : C → Submodule (𝓞 B.host.E) (Fin (B.R.N B.R.m) → B.host.E)) (U : C → Subgroup (TC.GA B (B.R.N B.R.m))) (chi : ∀ β, U β →* ℂˣ) (y : (I.stp u a B.R.m).Cl → TC.GA B (B.R.N B.R.m)) (st : ∀ c, (I.stp u a B.R.m).Stab c → GL (Fin (B.R.N B.R.m)) B.host.E) (k : C → TC.GA B (B.R.N B.R.m)), I.Reads u a B.R.m chOf Lb U chi y st k → (∀ β, I.TopPt l Z u a (k β)) → ∀ β, (∃ q : Formalism.L2.Col.ChPt (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u B.R.m, TC.PtOf (k β) q) ∧ ∀ P ∈ I.SQ, P ∉ I.Q a → (k β).1.map (adAt B.host.F P) = 1 := by
  intro B X I hI hP l Z u a C chOf Lb U chi y st k hR hTop β
  have hPr := (base_fields_primes_ok B X).2.1
  haveI : NeZero (B.R.N B.R.m - 1) := ⟨by
    rw [Formalism.L2.Col.rank_X'_eq]
    have h1 := B.R.two_le_m
    have h2 : 1 ≤ B.R.t := B.R.t_odd.pos
    have h3 : 2 ≤ B.R.m * B.R.t := le_trans h1 (Nat.le_mul_of_pos_right _ h2)
    omega⟩
  refine ⟨⟨_, GlobalTheory.Mem.Col2.TopPtModel.topPt_base I l Z (hTop β)⟩, fun P hP hPa => ?_⟩
  obtain ⟨b, hb⟩ := (ColIn.mem_SQ I).1 hP
  have hq := (TwistPrimes.twist_primes_away I hI).2 u b P hb
  have hsP := sel_under_of_mem_QE I hI hb
  refine GlobalTheory.Mem.Col2.TopPtModel.adAt_of_prV P (hR.k_off β _ ?_ ?_ (Or.inr ?_))
  · exact GlobalTheory.Mem.Col2.ChEx.T_notMem_qv I hI hPr u b ⟨P, hb⟩
  · rintro ⟨P', hP', hv⟩
    have hsP' := sel_under_of_mem_QE I hI hP'
    apply hPa
    have e : P' = P := by rw [← hsP', ← hsP]; exact congrArg I.sel hv
    exact e ▸ hP'
  · intro j hj
    have hv : P.under (𝓞 B.host.F) ∈ Formalism.L2.Col.plUnder B.fields.F (B.primes X).vGs := by
      refine (Formalism.L2.Col.plUnder_vGs B.sp.cm hPr _).2 ?_
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr hj
    obtain ⟨w, hw, hov⟩ := hv
    have hovP : Formalism.L2.Col.IsOver (P.under (𝓞 B.host.F)) P := rfl
    rcases Formalism.L2.Col.rll_over_cases B.sp.cm hovP hov with e | e
    · exact hq.1.2.1 (e ▸ hw)
    · exact hq.1.2.2.2.1 (e ▸ hw)
end GlobalTheory.Mem.Col2.TopBase
