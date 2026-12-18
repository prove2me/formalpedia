-- Prove2me | solution 1 for GlobalTheory.ThetaCplV.closure_le_stabOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T05:02:58.277497+00:00
-- url     : https://prove2.me/submissions/a4331705-4509-401b-9c78-8a19f835b47a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_c1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaArchimedean
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_84.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyRationalUnitary
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_cf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrabilityStatement
import Definitions.hex_3c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleInnerUnitaryCompatibleStatement
import Definitions.hex_e6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleCharacterTwistStatement
import Definitions.hex_40.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalNormIdentityStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleGlobalLiftIdentityStatement
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantThetaStatement
import Definitions.hex_73.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalCompactInvariantStatement
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizableApproximationStatement
import Definitions.hex_6a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupCompactInterFiniteStatement
import Definitions.hex_2c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryDenseClosureLocalStatement
import Definitions.hex_01.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCompactOrbitFiniteDimStatement
import Definitions.hex_b9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementActsByScalarStatement
import Definitions.hex_17.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimKStableContinuousInvariantStatement
import Definitions.hex_1f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleUnramifiedIdentity
import Theorems.hex_a7.hex_f7.Thm_GlobalTheory_ThetaCplV_exists_level
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c6.hex_02.Thm_GlobalTheory_Mem_DefiniteMeasure_exists_level
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_92.hex_c6.Thm_GlobalTheory_RealConjFac_inv_mem_UAt
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_SplitWeil_Model_om_mul
import Theorems.hex_1d.hex_89.Thm_GlobalTheory_SplitWeil_om_mul
import Theorems.hex_5a.hex_9d.Thm_GlobalTheory_T_finite_unitary_dense_closure_local
import Theorems.hex_de.hex_15.Thm_GlobalTheory_ThetaFacCompl_inv_mem_KInf
import Theorems.hex_34.hex_77.Thm_GlobalTheory_ThetaFacCompl_inv_mem_UAt
import Theorems.hex_c8.hex_56.Thm_GlobalTheory_ThetaSpace_exists_level
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
  GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
noncomputable section
open GlobalTheory GlobalTheory.ThetaCplV
open scoped ComplexConjugate
open GlobalTheory.ThetaFacCompl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThetaCplV
theorem _root_.solution (hK : KP) {B : Base F E} {M : Model σ Y W} {χX χW : Chr F E} {om : Rep σ Y W}
    {r s r' s' : ℕ} (hP : IsPair B M χX χW om r s r' s') (N : Submodule ℂ (Fn F n d)) (hND : N ≤ PolData B M)
    (hfin : ∀ v : Pl F, ∀ h ∈ UAt σ W (evFin F v), ∀ Φ ∈ N, om (1, h) Φ ∈ N)
    (hcpt : ∀ k ∈ KInf σ W B.emb, ∀ Φ ∈ N, om (1, k) Φ ∈ N) (Kf : Subgroup (UA σ W.J)) (hKf : Kf ≤ finU σ W.J) :
    Subgroup.closure (KInf σ W B.emb ∪ (Kf : Set (UA σ W.J))) ≤ stabOf om N := by
  have h1 : Subgroup.closure (⋃ v : Pl F, UAt σ W (evFin F v)) ≤ stabOf om N := by
    rw [Subgroup.closure_le]
    intro h hh
    obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hh
    exact fun Φ hΦ => ⟨hfin v h hv Φ hΦ, hfin v _ (inv_mem_UAt _ hv) Φ hΦ⟩
  have h2 : ∀ h ∈ finU σ W.J, ∀ Φ ∈ N, om (1, h) Φ ∈ N := by
    intro h hh Φ hΦ
    obtain ⟨U, hU, hfix⟩ := exists_level hK hP (hND hΦ)
    obtain ⟨h', hh', hU', hf'⟩ := GlobalTheory.T.finite_unitary_dense_closure_local F E σ d W hP.base.cm h hh U hU
    have e : h = h' * (h'⁻¹ * h) := by group
    rw [e, om_mul, hfix _ hU' hf']
    exact (h1 hh' Φ hΦ).1
  rw [Subgroup.closure_le]
  rintro k (hk | hk)
  · exact fun Φ hΦ => ⟨hcpt k hk Φ hΦ, hcpt _ (inv_mem_KInf _ hk) Φ hΦ⟩
  · exact fun Φ hΦ => ⟨h2 k (hKf hk) Φ hΦ, h2 _ (inv_mem (hKf hk)) Φ hΦ⟩
end GlobalTheory.ThetaCplV
