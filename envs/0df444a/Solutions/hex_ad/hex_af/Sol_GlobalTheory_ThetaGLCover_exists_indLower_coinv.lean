-- Prove2me | solution 1 for GlobalTheory.ThetaGLCover.exists_indLower_coinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:13:43.574123+00:00
-- url     : https://prove2.me/submissions/0dc92959-5d02-4f44-b643-6b9858860070

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Definitions.hex_34.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingTopEmb
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatSweepSmoothlyInduced
import Definitions.hex_e4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankFiltrationExists
import Definitions.hex_fc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmIndCoinvariants
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_28.hex_8b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfFiniteDimensional
import Definitions.hex_31.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteLengthLeviQuotient
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_72.hex_38.Thm_GlobalTheory_SmGL_IndCoinv_smInd_coinvariants
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_ee.hex_59.Thm_GlobalTheory_SmGL_LeviInt_levi_integral_facts
import Theorems.hex_0e.hex_7a.Thm_GlobalTheory_SmGL_exists_open_normalised_subgroup_subset
import Theorems.hex_d8.hex_a8.Thm_GlobalTheory_SmGL_isSmoothChar_deltaHalf
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences Matrix Topology
open GlobalTheory GlobalTheory.ThetaGLCover
open GlobalTheory.RankStrataProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype d] [DecidableEq d]
namespace GlobalTheory.ThetaGLCover
theorem _root_.solution (e : c ⊕ d ≃ a) {V U Γ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U]
    [Module ℂ U] {σ : Representation ℂ (Levi k (Two c d)) V} {τ : Representation ℂ (Levi k (Two c d)) U}
    (hσ : IsSmooth σ) (A : σ.IntertwiningMap τ) (T : Γ → σ.IntertwiningMap σ) (hA : Function.Surjective A)
    (hT : ∀ x, A x = 0 → x ∈ Submodule.span ℂ {y : V | ∃ γ z, y = T γ z - z}) :
    ∃ q : IndSpLower (two e) σ →ₗ[ℂ] IndSpLower (two e) τ, Function.Surjective q ∧
      (∀ g f, q (parIndLower (two e) σ g f) = parIndLower (two e) τ g (q f)) ∧
      ∀ f, q f = 0 → f ∈ Submodule.span ℂ {w : IndSpLower (two e) σ | ∃ (γ : Γ) (z : IndSpLower (two e) σ),
        ∀ x, w.1.1 x = T γ (z.1.1 x) - z.1.1 x} := by
  obtain ⟨-, -, -, -, -, hcont, hP, -, hPK⟩ := LeviInt.levi_integral_facts k _ a _ (opp (two e))
  obtain ⟨h1, h2⟩ := IndCoinv.smInd_coinvariants (GL a k) (parabLower k (two e)) (KO k a) hP
    SplitFlip.isCompact_KO hPK (exists_open_normalised_subgroup_subset k a) _ _ _ _
    (isSmooth_comp (isSmooth_twist hσ (isSmoothChar_deltaHalf k).inv) (leviProjLower k (two e)) hcont)
    (compMap (twistMap A (deltaHalf k _)⁻¹) (leviProjLower k (two e))) Γ
    (fun h => compMap (twistMap (T h) (deltaHalf k _)⁻¹) (leviProjLower k (two e))) hA hT
  refine ⟨(smIndMap (compMap (twistMap A (deltaHalf k _)⁻¹) (leviProjLower k (two e)))).toLinearMap, h1,
    fun _ _ => rfl, fun f hf => Submodule.span_mono ?_ (h2 f hf)⟩
  rintro _ ⟨γ, z, rfl⟩
  exact ⟨γ, z, fun _ => rfl⟩
end GlobalTheory.ThetaGLCover
