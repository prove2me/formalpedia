-- Prove2me | solution 1 for GlobalTheory.SplitDec.exists_split_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T21:01:50.874134+00:00
-- url     : https://prove2.me/submissions/ef6c4b4d-91ea-4dcd-9b9a-fcf962cebd08

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_c9.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StrongApproximationDecomposition
import Theorems.hex_ad.hex_08.Thm_GlobalTheory_SplitDec_int_iff
import Theorems.hex_41.hex_26.Thm_GlobalTheory_SplitDec_ev_eq_of_one
import Theorems.hex_f9.hex_f5.Thm_GlobalTheory_SplitDec_ev_eq_of_zero
import Theorems.hex_8c.hex_fd.Thm_GlobalTheory_SplitDec_exists_split_at
import Theorems.hex_07.hex_8c.Thm_GlobalTheory_SplitDec_one_apply_int
import Theorems.hex_76.hex_59.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_split
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_10.hex_d2.Thm_Formalism_FourierDecayAlt_P_A5x7_int_iff
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_19.hex_18.Thm_Formalism_L2_Ker_Seam_int_iff
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ee.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_int_iff
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_da.hex_db.Thm_GlobalTheory_IdemSupport_cA_algebraMap
import Theorems.hex_95.hex_f0.Thm_GlobalTheory_IdemSupport_exists_split
import Theorems.hex_c6.hex_01.Thm_GlobalTheory_IdemSupport_place_comp
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_IdemSupport_place_idem
import Theorems.hex_4c.hex_36.Thm_GlobalTheory_LastSteps_exists_split
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_Mem_Col2_IdxEx_Rep_int
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_2b.hex_2e.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_SplitIso_exists_split
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDec
open GlobalTheory.IdemSupport
variable {D : D7}
variable {Φ : AE D →+* FiniteAdeleRing (𝓞 D.host.E) D.host.E} (hΦ : Comp D Φ)
include hΦ
namespace GlobalTheory.SplitDec
theorem _root_.solution (V : HSp D) (T : Finset (HeightOneSpectrum (𝓞 D.host.E))) : ∀ h : GA D V,
    (∀ Q, (cP Q = Q ∨ Q ∉ T) → ∀ i j, Φ (mt V h i j) Q ∈ Q.adicCompletionIntegers D.host.E) →
    ∃ s ∈ splitPart V, ∃ k, IntM V k ∧ h = s * k := by
  induction T using Finset.induction_on with
  | empty =>
    intro h hh
    exact ⟨1, one_mem _, h, fun i j => (int_iff _).1 ((hΦ.int _).2 fun Q => hh Q (Or.inr (Finset.notMem_empty Q)) i j),
      (one_mul h).symm⟩
  | insert P T hPT ih =>
    intro h hh
    by_cases hP : cP P = P
    · refine ih h fun Q hQ => hh Q ?_
      by_cases hQP : Q = P
      · exact Or.inl (hQP ▸ hP)
      · exact hQ.imp_right fun h1 h2 => (Finset.mem_insert.1 h2).elim hQP h1
    · obtain ⟨e, he, ε, hε, hs⟩ := exists_split_at hΦ hP
      obtain ⟨-, p1, p0⟩ := place_comp hΦ hε
      have hf := place_idem hΦ hε
      have hcf := cA_algebraMap (D := D) ε
      generalize algebraMap (AF D.host.F) (AE D) ε = f at hs p1 p0 hf hcf
      obtain ⟨g₁, g₂, s₁, s₂, hg⟩ := exists_split V hf hcf h
      have t₁ := (suppF_iff V f g₁).1 s₁
      have t₂ := (suppF_iff V (1 - f) g₂).1 s₂
      rw [sub_sub_cancel] at t₂
      have t₃ : (1 - f) • mt V g₂ = (1 - f) • mt V h := by
        rw [hg, mt_mul, ← Matrix.smul_mul, t₁, Matrix.smul_mul, Matrix.one_mul]
      obtain ⟨s, hs', k, hk, e2⟩ := ih g₂ fun Q hQ i j => by
        by_cases hu : Q.under (𝓞 D.host.F) = P.under (𝓞 D.host.F)
        · rw [ev_eq_of_one (p1 Q hu) (congrFun (congrFun t₂ i) j)]
          exact one_apply_int hΦ V i j Q
        · rw [ev_eq_of_zero (p0 Q hu) (congrFun (congrFun t₃ i) j)]
          refine hh Q (hQ.imp_right fun h1 h2 => (Finset.mem_insert.1 h2).elim (fun h3 => hu (by rw [h3])) h1) i j
      refine ⟨g₁ * s, mul_mem (Subgroup.subset_closure ⟨e, he, ?_⟩) hs', k, hk, by rw [hg, e2, mul_assoc]⟩
      intro i j
      rw [hs]
      exact s₁ i j
end GlobalTheory.SplitDec
