-- Prove2me | solution 1 for GlobalTheory.MonoSplit.rat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:34:41.962953+00:00
-- url     : https://prove2.me/submissions/f303caff-6983-4929-9bdf-17960a109b74

import Mathlib
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SymRead
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Definitions.hex_30.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MonoAtOfSplitW
import Theorems.hex_03.hex_49.Thm_GlobalTheory_MonoSplit_rat_sec
import Theorems.hex_d1.hex_11.Thm_GlobalTheory_MonoSplit_rat_csec
import Theorems.hex_75.hex_b2.Thm_GlobalTheory_MonoSplit_form_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_c6.hex_44.Thm_Formalism_FG_InvIntVAux_decomp
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_bc.hex_c6.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_decomp
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_0e.hex_6d.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_decomp
import Theorems.hex_4a.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_decomp
import Theorems.hex_b2.hex_4a.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_decomp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_ab.hex_56.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_decomp
import Theorems.hex_15.hex_71.Thm_Formalism_FourierDecayAlt_P_NFx2_decomp
import Theorems.hex_1e.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_decomp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_71.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x8_decomp
import Theorems.hex_d4.hex_88.Thm_Formalism_GM_QuotientRingDecomposition_decomp
import Theorems.hex_85.hex_00.Thm_Formalism_GM_leadingTermLemmas_decomp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_74.hex_56.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_extendedWeightWeylDimension_star_star
import Theorems.hex_34.hex_4c.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_LowHighPartSplit_decomp
import Theorems.hex_9a.hex_cc.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_star_star
import Theorems.hex_5a.hex_18.Thm_Formalism_InvariantFactorPaths_KP_LL_decomp
import Theorems.hex_36.hex_b5.Thm_Formalism_L2_SG_Pf_LatDictZ_Z3_decomp
import Theorems.hex_cb.hex_ee.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_decomp
import Theorems.hex_37.hex_b5.Thm_Formalism_L2_SG_PoincareInHH_Cut_decomp
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_5b.hex_12.Thm_Formalism_LT_InvIntP_decomp
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_51.hex_5c.Thm_GlobalTheory_FinPl_FrameLat_cA_incA
import Theorems.hex_20.hex_2d.Thm_GlobalTheory_FinPl_FrameLat_csec_mem_iff
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_FinPl_FrameLat_decomp
import Theorems.hex_1d.hex_a5.Thm_GlobalTheory_FinPl_FrameLat_latV_supp
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_b3.hex_a9.Thm_GlobalTheory_OrientedSmall_cA_incA
import Theorems.hex_ec.hex_71.Thm_GlobalTheory_Proof_latticeSandwich_of_latticeNormalForm_decomp
import Theorems.hex_b3.hex_e9.Thm_GlobalTheory_Proof_lattice_normal_form_coordinates_decomp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_52.hex_12.Thm_PI_StabSplit_Alg_decomp
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_80.hex_be.Thm_PI_TwistedEisensteinNonvanishing_W_NTA_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel ValuativeRel Matrix NumberField
open GlobalTheory.FinPl.FrameLat GlobalTheory.SeeSaw.SplitLat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MonoSplit
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k)
namespace GlobalTheory.MonoSplit
theorem _root_.solution {S S' : HSp D} {L : Lat S} {L' : Lat S'} (M : Matrix (Fin S'.rank) (Fin S.rank) D.host.E)
    (M' : Matrix (Fin S.rank) (Fin S'.rank) D.host.E) (hL : IsSelfDualC S L) (hL' : IsSelfDualC S' L')
    (hadj : S'.gram * M = M'ᴴ * S.gram)
    (h : ∀ u : Fin S.rank → k, atW p u ∈ latV S L (· = p.v) → atW p (M.map (prE p) *ᵥ u) ∈ latV S' L' (· = p.v))
    (h' : ∀ u : Fin S'.rank → k, atW p u ∈ latV S' L' (· = p.v) → atW p (M'.map (prE p) *ᵥ u) ∈ latV S L (· = p.v))
    {y : Fin S.rank → AE D} (hy : y ∈ latV S L (· = p.v)) : rat M *ᵥ y ∈ latV S' L' (· = p.v) := by
  have e : y = (fun i => p.sec (p.pr (y i))) + fun i => cA D (p.sec (p.pr (cA D (y i)))) := by
    funext i
    rw [Pi.add_apply, p.sec_pr, p.sec_pr, RingHom.map_mul, cA_cA, ← add_mul, (idem_iff p _).1 (latV_supp hy i)]
  rw [e] at hy ⊢
  obtain ⟨h1, h2⟩ := (decomp hL _ _).1 hy
  rw [Matrix.mulVec_add, rat_sec, rat_csec]
  refine add_mem (h _ h1) ((csec_mem_iff hL' _).2 fun x hx => ?_)
  have h3 := (csec_mem_iff hL _).1 h2 _ (h' x hx)
  have hT : (M'ᴴ).map (prC p) = (M'.map (prE p))ᵀ := by
    ext i j
    change p.pr (cA D (incA D (star (M' j i)))) = p.pr (incA D (M' j i))
    rw [FrameLat.cA_incA, star_star]
  rw [form_eq] at h3 ⊢
  rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hadj, Matrix.map_mul, hT, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
    Matrix.vecMul_transpose]
end GlobalTheory.MonoSplit
