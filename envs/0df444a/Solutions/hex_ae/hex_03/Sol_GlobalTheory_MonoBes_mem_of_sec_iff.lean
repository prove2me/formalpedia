-- Prove2me | solution 1 for GlobalTheory.MonoBes.mem_of_sec_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:52:21.05668+00:00
-- url     : https://prove2.me/submissions/5556e044-5aec-4d5c-917b-cff9dda10559

import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsNormalFr
import Definitions.hex_d8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitLatMonoId
import Definitions.hex_a6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GoodPositionSplitLinesReadCompletionsAtPlace
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RatMulVecSec
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_83.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittProjAnisotropicMulVecLeviEq
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAll
import Definitions.hex_b1.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FrameTopAlt
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_c1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLatticeSplitsAlongWittNormalFrames
import Theorems.hex_73.hex_42.Thm_GlobalTheory_MonoBes_eq_sec_add_csec
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_c6.hex_44.Thm_Formalism_FG_InvIntVAux_decomp
import Theorems.hex_bc.hex_c6.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_decomp
import Theorems.hex_0e.hex_6d.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_decomp
import Theorems.hex_4a.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_decomp
import Theorems.hex_b2.hex_4a.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_decomp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ab.hex_56.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_decomp
import Theorems.hex_15.hex_71.Thm_Formalism_FourierDecayAlt_P_NFx2_decomp
import Theorems.hex_1e.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_decomp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_71.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x8_decomp
import Theorems.hex_d4.hex_88.Thm_Formalism_GM_QuotientRingDecomposition_decomp
import Theorems.hex_85.hex_00.Thm_Formalism_GM_leadingTermLemmas_decomp
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_34.hex_4c.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_LowHighPartSplit_decomp
import Theorems.hex_5a.hex_18.Thm_Formalism_InvariantFactorPaths_KP_LL_decomp
import Theorems.hex_36.hex_b5.Thm_Formalism_L2_SG_Pf_LatDictZ_Z3_decomp
import Theorems.hex_cb.hex_ee.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_decomp
import Theorems.hex_37.hex_b5.Thm_Formalism_L2_SG_PoincareInHH_Cut_decomp
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_5b.hex_12.Thm_Formalism_LT_InvIntP_decomp
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp
import Theorems.hex_20.hex_2d.Thm_GlobalTheory_FinPl_FrameLat_csec_mem_iff
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_FinPl_FrameLat_decomp
import Theorems.hex_1d.hex_a5.Thm_GlobalTheory_FinPl_FrameLat_latV_supp
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_FinPl_GlobImage_latV_supp
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_ec.hex_71.Thm_GlobalTheory_Proof_latticeSandwich_of_latticeNormalForm_decomp
import Theorems.hex_b3.hex_e9.Thm_GlobalTheory_Proof_lattice_normal_form_coordinates_decomp
import Theorems.hex_a0.hex_ab.Thm_GlobalTheory_SeeSaw_SplitLat_decomp
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_52.hex_12.Thm_PI_StabSplit_Alg_decomp
import Theorems.hex_80.hex_be.Thm_PI_TwistedEisensteinNonvanishing_W_NTA_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MonoBes
open GlobalTheory.FinPl GlobalTheory.SeeSaw.SplitLat
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.MonoBes
theorem _root_.solution (q : SplitPt D k) {S : HSp D} {L L' : Lat S} (hL : IsSelfDualC S L) (hL' : IsSelfDualC S L')
    (h : ∀ u : Fin S.rank → k, (fun i => q.sec (u i)) ∈ latV S L (· = q.v) ↔ (fun i => q.sec (u i)) ∈ latV S L' (· = q.v))
    {y : Fin S.rank → AE D} (hy : y ∈ latV S L (· = q.v)) : y ∈ latV S L' (· = q.v) := by
  have hs : ∀ i, y i ∈ idAt D (· = q.v) := fun i => FrameLat.latV_supp hy i
  rw [eq_sec_add_csec q hs] at hy ⊢
  have hy' := (FrameLat.decomp hL (fun i => q.pr (y i)) (fun i => q.pr (cA D (y i)))).1 hy
  refine (FrameLat.decomp hL' (fun i => q.pr (y i)) (fun i => q.pr (cA D (y i)))).2 ⟨(h _).1 hy'.1, ?_⟩
  have hd := (FrameLat.csec_mem_iff hL (fun i => q.pr (cA D (y i)))).1 hy'.2
  exact (FrameLat.csec_mem_iff hL' (fun i => q.pr (cA D (y i)))).2 fun x hx => hd x ((h x).2 hx)
end GlobalTheory.MonoBes
