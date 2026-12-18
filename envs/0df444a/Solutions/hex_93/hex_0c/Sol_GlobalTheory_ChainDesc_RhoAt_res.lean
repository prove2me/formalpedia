-- Prove2me | solution 1 for GlobalTheory.ChainDesc.RhoAt.res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T02:30:07.468815+00:00
-- url     : https://prove2.me/submissions/c869a0cd-cd3e-4676-83c3-5aa07373cc49

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_d6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFamilyFiniteLocallyFreeStatement
import Definitions.hex_e2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeNonzeroInFunctionField
import Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueRootOfPStatement
import Definitions.hex_17.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuasicoherentStatement
import Definitions.hex_a8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueLieDifferentialsStatement
import Definitions.hex_33.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverAdditiveStatement
import Definitions.hex_a1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverFreeModuleStatement
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverExactStatement
import Definitions.hex_e0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverQuotientStatement
import Definitions.hex_0e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuotientModuleStatement
import Definitions.hex_83.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPUniqueStatement
import Definitions.hex_77.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueBelowLengthStatement
import Definitions.hex_be.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPFibreStatement
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointFactorsAffineCoverStatement
import Definitions.hex_6b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverUniqueStatement
import Definitions.hex_bd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverCompatStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSectionsFiniteProjectiveStatement
import Definitions.hex_80.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainFiniteRelationsAffineOpenStatement
import Definitions.hex_72.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanBoundedDenominatorsStatement
import Definitions.hex_55.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverCompatStatement
import Definitions.hex_45.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActionGeneratedAdditiveStatement
import Definitions.hex_6b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverUniqueStatement
import Definitions.hex_25.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsNormalModelVectorBundle
import Theorems.hex_99.hex_78.Thm_GlobalTheory_ChainDesc_mv_one
import Theorems.hex_59.hex_e6.Thm_GlobalTheory_ChainDesc_map_rho_lift
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_06.hex_22.Thm_GlobalTheory_ChainDesc_RhoLocal_mv_one
import Theorems.hex_dc.hex_f1.Thm_GlobalTheory_ChainDesc_SheafJ_IsJ_res
import Theorems.hex_50.hex_b0.Thm_GlobalTheory_ChainDesc_SheafJ_mv_one
import Theorems.hex_52.hex_d6.Thm_GlobalTheory_ChainDesc_SheafPsi_mv_one
import Theorems.hex_00.hex_41.Thm_GlobalTheory_ChainDesc_SheafRho_mv_one
import Theorems.hex_c3.hex_f3.Thm_GlobalTheory_ChainDesc_UpLocJ_mv_one
import Theorems.hex_10.hex_2e.Thm_GlobalTheory_ChainDesc_UpSmallJ_mv_one
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_5c.hex_26.Thm_GlobalTheory_RingChain_MapDown_mv_one
import Theorems.hex_3e.hex_66.Thm_GlobalTheory_RingChain_RingDesc_mv_one
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  {p h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)} {M : Λ →+* Matrix (Fin h) (Fin h) ℤ}
  (C : ChainsBp p h o Lie Om π γ)
variable {C}
set_option maxHeartbeats 800000
namespace GlobalTheory.ChainDesc
namespace RhoAt
theorem _root_.solution (hS : IsSys C M) {U U' : AffOp B.X} (hle : U'.1 ≤ U.1) {w : Γ(Om.V, U.1)} {y : (C U).L 0}
    (hy : RhoAt C U (w, y)) : ∃ s : Γ(Om.V, U'.1) × (C U').L 0,
      s.1 = resM Om.V hle w ∧ s.2.1 = piMap (AffOp.res hle) (Fin h) y.1 ∧ RhoAt C U' s := by
  obtain ⟨-, l, m, -, hm, k⟩ := hS.1 U U' hle
  obtain ⟨y', h1, h2⟩ := map_rho_lift k (hm w) hy
  exact ⟨(resM Om.V hle w, y'), rfl, h1.trans (mv_one _ _), h2⟩
end RhoAt
end GlobalTheory.ChainDesc
