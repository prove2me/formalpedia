-- Prove2me | solution 1 for GlobalTheory.SkewLevel.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:38:57.980707+00:00
-- url     : https://prove2.me/submissions/838be6bb-ca9b-471f-9b99-7fa2e56edf08

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdemEmpty
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
import Definitions.hex_88.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletedLatticeHalfIffFrameMatrixIntegral
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLevelDatumReferenceTupleSmallField
import Definitions.hex_c5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TranslateSumVacuumMovedByAdelicPair
import Definitions.hex_9b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletedLatticeConjugateHalfIffDual
import Definitions.hex_66.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalFinitePartMemHomLatticeCompletionIff
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardPairLatticeLocallyOrthonormalBasis
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_0e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSumInfPartIntegralOneSubMem
import Definitions.hex_dd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetIffMaximalLevelCongruentConjIdeal
import Definitions.hex_11.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqTopOfOneMem
import Theorems.hex_c9.hex_7b.Thm_GlobalTheory_SkewLevel_finRat_mem_iff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f9.hex_4d.Thm_Formalism_NormUnitaryCountingLemmas_NU_sub_sub
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_2d.hex_84.Thm_GlobalTheory_AdForm_RatLat_eq_of_parts
import Theorems.hex_ea.hex_f7.Thm_GlobalTheory_AdTh_LatOf_eq_of_parts
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_46.hex_47.Thm_GlobalTheory_Dict_DualMark_nsmul_mem
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_67.hex_34.Thm_GlobalTheory_FrameLoc_eq_of_parts
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9d.hex_e9.Thm_GlobalTheory_HolomorphicArc_nsmul_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_LatVac_latO_selfDual_approx_sign
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_0c.Thm_GlobalTheory_LogDR_Chart_HasImage_sub_mem
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_PlaceModel_inv_smul_nsmul
import Theorems.hex_e2.hex_b5.Thm_GlobalTheory_RatSelfDual_finRat_mem_iff
import Theorems.hex_1d.hex_c3.Thm_GlobalTheory_SW_Emb_sub_mem
import Theorems.hex_93.hex_23.Thm_GlobalTheory_SemiChar_latO_inf
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_f2.Thm_GlobalTheory_VacUnique_finRat_inf
import Theorems.hex_63.hex_fc.Thm_GlobalTheory_VacUnique_latO_inf
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_67.hex_cc.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_eq_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BotSmallDict GlobalTheory.NormExact
open scoped Pointwise
open scoped nonZeroDivisors
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.SkewLevel
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {LS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {LT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.SkewLevel
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hcc : D.host.ccK = ⊤) (gS : S.gram = 1) (hLS : IsStdLat LS)
    (hLT : IsStdLat LT) (hS : IsSelfDualC S LS) (hT : IsSelfDualC T LT) {k : ℕ} (hk : 0 < k) {u : WO S T}
    (hu : u ∈ latO S T LS LT (fun _ => True)) :
    ∃ γ ∈ YYl D (stdL D S.rank) (stdL D T.rank), ∃ v ∈ latO S T LS LT (fun _ => True),
      u = GlobalTheory.VacUnique.finRat S T γ + k • v := by
  have hi := GlobalTheory.VacUnique.latO_inf S T _ _ _ hu
  obtain ⟨ρ, ⟨M, rfl⟩, v, hv, h⟩ := (GlobalTheory.LatVac.latO_selfDual_approx_sign D ψ S T LS LT hψ hS hT).2.1
    (incA D (k : D.host.E)⁻¹ • u) (Matrix.ext fun i j => by
      have : infPart D (u i j) = 0 := congrFun (congrFun hi i) j
      change infPart D (incA D (k : D.host.E)⁻¹ * u i j) = 0
      rw [RingHom.map_mul, this, mul_zero])
  have hv' := GlobalTheory.VacUnique.latO_inf S T _ _ _ hv
  have e1 : incA D (k : D.host.E)⁻¹ • u = GlobalTheory.VacUnique.finRat S T M + v := by
    refine GlobalTheory.AdForm.RatLat.eq_of_parts (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => ?_)
    · have h1 : infPart D (u i j) = 0 := congrFun (congrFun hi i) j
      have h2 : infPart D (v i j) = 0 := congrFun (congrFun hv' i) j
      have h3 : infPart D (GlobalTheory.VacUnique.finRat S T M i j) = 0 := congrFun (congrFun (GlobalTheory.VacUnique.finRat_inf S T M) i) j
      change infPart D (incA D (k : D.host.E)⁻¹ * u i j) = infPart D (GlobalTheory.VacUnique.finRat S T M i j + v i j)
      rw [RingHom.map_mul, RingHom.map_add, h1, h2, h3, mul_zero, add_zero]
    · have h1 : finPart D (incA D (k : D.host.E)⁻¹ * u i j - incA D (M i j) - v i j) = 0 := congrFun (congrFun h i) j
      have h3 : finPart D (GlobalTheory.VacUnique.finRat S T M i j) = finPart D (incA D (M i j)) := rfl
      change finPart D (incA D (k : D.host.E)⁻¹ * u i j) = finPart D (GlobalTheory.VacUnique.finRat S T M i j + v i j)
      rw [RingHom.map_sub, RingHom.map_sub, sub_sub, sub_eq_zero] at h1
      rw [RingHom.map_add, h3, h1]
  have e2 : u = GlobalTheory.VacUnique.finRat S T (k • M) + k • v := by
    rw [map_nsmul, ← smul_add, ← e1, smul_comm, GlobalTheory.PlaceModel.inv_smul_nsmul S T hk]
  refine ⟨k • M, (finRat_mem_iff hψ hcc gS hLS hLT hS hT _).1 ?_, v, hv, e2⟩
  rw [← sub_eq_iff_eq_add] at e2
  rw [← e2]
  exact sub_mem hu (nsmul_mem hv k)
end GlobalTheory.SkewLevel
