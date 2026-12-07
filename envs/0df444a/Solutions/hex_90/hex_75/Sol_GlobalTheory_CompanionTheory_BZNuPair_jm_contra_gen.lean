-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZNuPair.jm_contra_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:32:16.737196+00:00
-- url     : https://prove2.me/submissions/3faee25b-b570-41ba-9c2c-856784a28c93

import Mathlib
import Definitions.hex_64.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_CuspPairSubGeneric
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_50.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInvAddChar
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrrRepInjectiveStatement
import Definitions.hex_ae.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingTwistedDeterminantSubquotientStatement
import Definitions.hex_47.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitImgMono
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_de.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissible
import Definitions.hex_a8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOfEquiv
import Definitions.hex_41.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetTwistedQuotientStatement
import Definitions.hex_b0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerKernelPullbackJacquetStatement
import Definitions.hex_09.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetThetaReverseBlocksStatement
import Definitions.hex_a2.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTwoBlockInjectiveIrreducibleStatement
import Definitions.hex_d6.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTwoBlockSubquotientTensorStatement
import Definitions.hex_8f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NuPairOfAdmissibility
import Theorems.hex_71.hex_3c.Thm_GlobalTheory_CompanionTheory_BZNuPair_isSubquotient_of_comp
import Theorems.hex_07.hex_81.Thm_GlobalTheory_CompanionTheory_BZNuPair_thetaL_surjective
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_07.hex_60.Thm_GlobalTheory_CompanionTheory_GKLocalProof_gkLocal
import Theorems.hex_ad.hex_3b.Thm_GlobalTheory_CompanionTheory_JacquetCongr_jm_congr_of_equiv
import Theorems.hex_c6.hex_ec.Thm_GlobalTheory_CompanionTheory_JmThetaInv_thetaL_surjective
import Theorems.hex_47.hex_05.Thm_GlobalTheory_CompanionTheory_ThetaProd_piTensor_comp_thetaL
import Theorems.hex_03.hex_cc.Thm_GlobalTheory_CompanionTheory_ThetaW_comp_thetaW_equiv_contra
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_b4.hex_65.Thm_GlobalTheory_JacStages_isSubquotient_of_comp
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ec.hex_56.Thm_GlobalTheory_T_jacquet_theta_reverse_blocks
import Theorems.hex_14.hex_60.Thm_GlobalTheory_Whittaker_IsGeneric_of_injective
import Theorems.hex_05.hex_b2.Thm_GlobalTheory_Whittaker_IsGeneric_of_surjective
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir Zc GlobalTheory.CompanionTheory.BZNuPair Zc.Cos GlobalTheory.CompanionTheory.ThetaProd GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.BZNuPair
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {h N : ℕ} (u : Fin h → IrrGL k)
    (hd : ∑ a, (u a).1 = N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth π) (hi : π.IsIrreducible)
    (H : jm u hd (contra π) ≠ 0) : jm (dualRev hA u) (sum_dualRev hA u hd) π ≠ 0 := by
  have hGK := GlobalTheory.CompanionTheory.GKLocalProof.gkLocal (k := k) hA
  obtain ⟨E1⟩ := GlobalTheory.CompanionTheory.ThetaW.comp_thetaW_equiv_contra hGK N π hs hi
  have h1 : jm u hd (π.comp (thetaW k N)) ≠ 0 := by
    rwa [GlobalTheory.CompanionTheory.JacquetCongr.jm_congr_of_equiv u hd _ _ ⟨E1⟩]
  have h2 := jhMult_ne_zero_iff.1 h1
  have hd' : ∑ a, (u (Fin.rev a)).1 = N := sum_dualRev hA u hd
  obtain ⟨E2⟩ := GlobalTheory.T.jacquet_theta_reverse_blocks k h N (fun a => (u a).1) hd hd' V π
  have h3 := h2.trans (IsSubquotient.of_injective E2.toIntertwiningMap E2.injective)
  have T1 := piTensorRevEquiv (fun a => (u a).rep)
  have T2 := compEquiv (piTensorEquiv fun a => blockEquiv hA hGK u a) (revPi fun a => GL (Fin (u a).1) k)
  have T3 := equivOfEq (piTensor_comp_thetaL (k := k) (fun a => (u a).1) fun a => (dualRev hA u a).rep)
  have TT := (T1.trans T2).trans T3
  have h4 := (IsSubquotient.of_surjective TT.toIntertwiningMap TT.surjective).trans h3
  exact jhMult_ne_zero_iff.2 (isSubquotient_of_comp _ (thetaL_surjective _) h4)
end GlobalTheory.CompanionTheory.BZNuPair
