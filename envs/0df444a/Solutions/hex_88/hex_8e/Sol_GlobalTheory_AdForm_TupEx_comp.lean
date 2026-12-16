-- Prove2me | solution 1 for GlobalTheory.AdForm.TupEx.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:10:17.838651+00:00
-- url     : https://prove2.me/submissions/8cc45308-27cf-4826-ac38-4b44641b03f8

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
import Theorems.hex_4f.hex_30.Thm_GlobalTheory_AdForm_TupEx_liftKA
import Theorems.hex_06.hex_21.Thm_GlobalTheory_AdForm_TupEx_levData
import Theorems.hex_61.hex_72.Thm_GlobalTheory_AdForm_TupEx_pointOf
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_0b.hex_e4.Thm_Formalism_FourierDecayAlt_P_DiscFubiniVolume_hp1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_0d.hex_5a.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_idx
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_5c.hex_8e.Thm_GlobalTheory_ChartLevRead_levData
import Theorems.hex_30.hex_69.Thm_GlobalTheory_Mem_Col2_IsPtOf_extTo
import Theorems.hex_9f.hex_3a.Thm_GlobalTheory_RecDict_exists_isDetRoot
import Theorems.hex_4d.hex_51.Thm_GlobalTheory_TwU_KapLawLt_stab
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_90.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_chain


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
set_option maxHeartbeats 2000000
namespace GlobalTheory.AdForm.TupEx
theorem _root_.solution {B : Base} {X : PreX B.toPre} (I : TC B X) (hI : I.Ok) (hP : TC.Pins B X) (l : I.Laws) (Z : TC.Later B (I.cols l))
    (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) {C : Type} {bad : Set (HeightOneSpectrum (𝓞 B.host.F))} (chOf : (I.stp u a i).Cl → C)
    (K : ∀ β : C, LevelChart (I.rec7 l Z) (B.T u) bad i hi (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1)
      (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c.1))) (k : C → TC.GA B (B.R.N i))
    (hR : I.Reads u a i chOf (fun β => (K β).lev.Lb) (fun β => (K β).lev.U) (fun β => (K β).lev.chi)
      (fun c => ((K (chOf c)).y ⟨c, rfl⟩).1) (fun c s => ((K (chOf c)).stabI ⟨c, rfl⟩ s).1) k) (hb : ∀ β, BaseOk I u a i (k β)) :
    ∃ (kA : C → GA (I.rec7 l Z) ((I.rec7 l Z).sp.X i)) (xr : C → (AE (I.rec7 l Z))ˣ) (b0 : C → Idx I.sel (I.tup a) (I.idx a) i)
      (p0 : C → PtAt B.R I.sel (I.tup a) (I.cst a) u i) (U : C → Subgroup (GA (I.rec7 l Z) ((I.rec7 l Z).sp.X i)))
      (chi : ∀ β, U β →* ℂˣ) (h : ∀ β : C, {c // chOf c = β} → GA (I.rec7 l Z) ((I.rec7 l Z).sp.X i)),
      (∀ β, kA β ∈ GfC _ ∧ finM _ (rankN (I.rec7 l Z) i hi) (kA β) = (k β).1 ∧ IsDetRoot _ (kA β) (xr β)) ∧
      (∀ β, TC.PtOf (k β) (extTo I.SQ (p0 β).1.1) ∧ (p0 β).1.1.deco.1.N = Formalism.L2.Col.stdLat B.fields.E (B.R.N i)) ∧
      (∀ c, c.1 = b0 (chOf c) ∧ cosetIn ((I.stp u a i).rep c) = cosetIn (p0 (chOf c))) ∧
      (∀ β g, g ∈ U β ↔ g ∈ GfC _ ∧ ∃ κ : (K β).lev.U, κ.1.1 = finM _ (rankN (I.rec7 l Z) i hi) g) ∧
      (∀ β (g : U β) (κ : (K β).lev.U), κ.1.1 = finM _ (rankN (I.rec7 l Z) i hi) g.1 → chi β g = (K β).lev.chi κ) ∧
      (∀ β c, h β c ∈ GfC _ ∧ finM _ (rankN (I.rec7 l Z) i hi) (h β c) = ((K β).y c).1.1) := by
  choose kA hkA using fun β => liftKA I hI hP l Z i hi (k β) (hR.k_std β)
  choose xr hxr using fun β => GlobalTheory.RecDict.exists_isDetRoot (I.rec7 l Z) _ (kA β)
  choose b0 p0 hp1 hp2 hp3 using fun β => pointOf I hI hP l u a i hi chOf _ _ _ _ _ k hR β (hb β)
  choose U chi h hU hchi hh using fun β => levData I l Z i hi (K β)
  exact ⟨kA, xr, b0, p0, U, chi, h, fun β => ⟨(hkA β).1, (hkA β).2, hxr β⟩, fun β => ⟨hp1 β, hp2 β⟩,
    fun c => hp3 (chOf c) c rfl, hU, hchi, hh⟩
end GlobalTheory.AdForm.TupEx
