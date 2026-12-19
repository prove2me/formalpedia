-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk.ckAdd_of_flags
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T04:53:17.491742+00:00
-- url     : https://prove2.me/submissions/46e6fc7e-3a18-4cba-8709-29fe2f4718e0

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_56.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Inhabit
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_3d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBaseExtensionStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChainStatement
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_5c.hex_72.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtensionStatement
import Definitions.hex_ea.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtensionUniqueStatement
import Definitions.hex_4e.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleShortExactStatement
import Definitions.hex_71.hex_52.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagPairBaseExtensionStatement
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Definitions.hex_f3.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubQuotientStatementStatement
import Definitions.hex_65.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementB
import Theorems.hex_f3.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_sameGeneric_sub
import Theorems.hex_99.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_sameGeneric_quot
import Theorems.hex_ce.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_rank_add
import Theorems.hex_ce.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_length_classList
import Theorems.hex_f7.hex_ac.Thm_GlobalTheory_T_chern_class_on_flag_pair
import Theorems.hex_90.hex_9e.Thm_GlobalTheory_T_sub_quotient_statement
import Theorems.hex_15.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_congr_d5bce3c2f1d6
import Theorems.hex_30.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_isModelOver_iff_72f2abf14dfc
import Theorems.hex_64.hex_71.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_sameGeneric_iff_485a1f910745
import Theorems.hex_89.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ChernClassOnFlagPair_length_classList_7f0bb089d334
import Theorems.hex_83.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Objects_isModelOver_iff_82cd95b74825
import Theorems.hex_da.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isPairExpansion_psum_537ba6a9a7c8
import Theorems.hex_88.hex_f6.Thm_PositivityTheory_Xgn_A_join_model_isModelOver_iff
import Theorems.hex_04.hex_12.Thm_PositivityTheory_Xgn_A_s_pullback_length_classList


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω]
  [Algebra O Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N N₁ N₂ : ℕ} {V V₁ V₂ : Type} [AddCommGroup V] [Module Ω V]
  [AddCommGroup V₁] [Module Ω V₁] [AddCommGroup V₂] [Module Ω V₂]
namespace GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {x : (Σ k, ι k) → Ω} {d : ℕ}
    {E E' : ChartBundle O (mseg x) N V} {i : V₁ →ₗ[Ω] V} {p : V →ₗ[Ω] V₂}
    {E₁ E₁' : ChartBundle O (mseg x) N₁ V₁} {E₂ E₂' : ChartBundle O (mseg x) N₂ V₂}
    (hS : Setup x d E E' i p E₁ E₁' E₂ E₂') (ha : HasFlag ϖ x E E') (hb : HasFlag ϖ x E₁ E₁')
    (hc : HasFlag ϖ x E₂ E₂') : CkAdd x d E E' E₁ E₁' E₂ E₂' := by
  obtain ⟨hM, hs, h, h'⟩ := hS
  obtain ⟨hK, hM'⟩ := (GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.isModelOver_iff O _ d).1 hM
  obtain ⟨w, w', b, b', f, g, hf⟩ := ha
  obtain ⟨w₁, w₁', b₁, b₁', f₁, g₁, hf₁⟩ := hb
  obtain ⟨w₂, w₂', b₂, b₂', f₂, g₂, hf₂⟩ := hc
  have hN : N = N₁ + N₂ := rank_add h.1 h.2.1 h.2.2.1 w w₁ w₂
  have hN₂ : N₂ = N - N₁ := by omega
  subst hN₂
  have s0 := (GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.sameGeneric_iff hϖ x E E').1 hs
  have s1 := (GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.sameGeneric_iff hϖ x E₁ E₁').1
    (sameGeneric_sub hs h h')
  have s2 := (GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.sameGeneric_iff hϖ x E₂ E₂').1
    (sameGeneric_quot hs h h')
  intro k hk1 hk2 q L Q hQ
  have c0 := (GlobalTheory.T.chern_class_on_flag_pair O ϖ hϖ Ω K ι x d hK hM' N V E E' s0 w w' b b' f g hf).1 k hk1 hk2
    (psumExpansion N k) (isPairExpansion_psum N k) q L Q hQ
  have c1 := (GlobalTheory.T.chern_class_on_flag_pair O ϖ hϖ Ω K ι x d hK hM' N₁ V₁ E₁ E₁' s1 w₁ w₁' b₁ b₁' f₁ g₁ hf₁).1 k hk1
    hk2 (psumExpansion N₁ k) (isPairExpansion_psum N₁ k) q L Q hQ
  have c2 := (GlobalTheory.T.chern_class_on_flag_pair O ϖ hϖ Ω K ι x d hK hM' (N - N₁) V₂ E₂ E₂' s2 w₂ w₂' b₂ b₂' f₂ g₂ hf₂).1
    k hk1 hk2 (psumExpansion (N - N₁) k) (isPairExpansion_psum (N - N₁) k) q L Q hQ
  rw [c0, c1, c2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [← mul_add]
  congr 1
  exact GlobalTheory.T.sub_quotient_statement O ϖ hϖ Ω K ι x d hM' N N₁ V V₁ V₂ E E' E₁ E₁' E₂ E₂' i p h.1 h.2.1 h.2.2.1 s0
    (fun c hc => ⟨fun z => by rw [(h.2.2.2 c hc).1]; rfl, fun z => by rw [(h'.2.2.2 c hc).1]; rfl,
      fun q => by rw [(h.2.2.2 c hc).2]; rfl, fun q => by rw [(h'.2.2.2 c hc).2]; rfl⟩)
    w w' b b' f g hf w₁ w₁' b₁ b₁' f₁ g₁ hf₁ w₂ w₂' b₂ b₂' f₂ g₂ hf₂ k (psumExpansion N k)
    (psumExpansion N₁ k) (psumExpansion (N - N₁) k) (isPairExpansion_psum N k)
    (isPairExpansion_psum N₁ k) (isPairExpansion_psum (N - N₁) k) (classList L μ)
    (by rw [length_classList _ hQ hμ]; omega)
end GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk
