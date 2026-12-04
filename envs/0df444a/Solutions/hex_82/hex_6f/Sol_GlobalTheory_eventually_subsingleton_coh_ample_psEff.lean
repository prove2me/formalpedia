-- Prove2me | solution 1 for GlobalTheory.eventually_subsingleton_coh_ample_psEff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:13:54.576322+00:00
-- url     : https://prove2.me/submissions/19b2ec25-a632-4c94-8a0a-8acc231e0fa3

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_4f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistConeVanishing
import Definitions.hex_2a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPowerHigherCohomVanishingPullbackIffPushfStatement
import Definitions.hex_91.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPowerVanishingInductionBySectionSqTensorStatement
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSupportKerMulSectionOfNonvanishingStatement
import Definitions.hex_36.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSubsingletonCohTwistTensLbPowStatement
import Definitions.hex_5c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SupportPushforwardSubsetImageOfIsClosedImmersionStatement
import Definitions.hex_dd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallySubsingletonCohAmplePsEff
import Theorems.hex_9c.hex_78.Thm_GlobalTheory_TwistConeVanishing_of_isZero
import Theorems.hex_bb.hex_e3.Thm_GlobalTheory_TwistConeVanishing_of_shortExact
import Theorems.hex_14.hex_ee.Thm_GlobalTheory_TwistConeVanishing_of_generic
import Theorems.hex_5d.hex_52.Thm_GlobalTheory_FiniteCohTwists_of_isZero
import Theorems.hex_3d.hex_b4.Thm_GlobalTheory_FiniteCoh_of_isZero
import Theorems.hex_a1.hex_48.Thm_GlobalTheory_IsAmpleLB_pull_of_isClosedImmersion
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_fc.hex_5a.Thm_GlobalTheory_IsNef_pull_of_isClosedImmersion
import Theorems.hex_ed.hex_3b.Thm_GlobalTheory_ProjSpace_isProjOver_comp_of_isClosedImmersion
import Theorems.hex_53.hex_d0.Thm_GlobalTheory_ProperFinite_isFiniteQC_pushforward
import Theorems.hex_ac.hex_a4.Thm_GlobalTheory_QCoh_IsFiniteQC_of_isZero
import Theorems.hex_88.hex_1a.Thm_GlobalTheory_QCoh_IsFiniteQC_of_shortExact
import Theorems.hex_34.hex_2f.Thm_GlobalTheory_QCoh_devissage
import Theorems.hex_ff.hex_62.Thm_GlobalTheory_T_support_pushforward_subset_image
import Theorems.hex_60.hex_d3.Thm_GlobalTheory_T_twistedPowerHigherCohomVanishing_pullback_iff_pushforward
import Theorems.hex_59.hex_fc.Thm_GlobalTheory_isNoetherian_of_isProjOver
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Sp k), IsProjOver f → ∀ A N : LB X, IsAmpleLB A → N.IsLB → (∀ Z : Closeds X, IsIrreducible (Z : Set X) → IsPsEff (N.pull (redι Z))) → ∀ F : X.Modules, IsFiniteQC F → ∃ j₀ : ℕ, ∀ j m : ℕ, j₀ ≤ j → m ≤ j → ∀ p, 0 < p → Subsingleton (coh (twist F (tens (lbPow A j) (lbPow N m))) p) := by
  intro k _ X f hf A N hA hN hpe F hF
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_isProjOver hf
  refine devissage X (TwistConeVanishing A N) (fun _ h => .of_isZero hA.isLB hN h)
    (fun _ hS _ _ h₁ h₃ => .of_shortExact hA.isLB hN hS h₁ h₃) ?_ F hF
  intro Z hZ hsmall G hG
  haveI := hG
  haveI := isIntegral_red hZ
  have hAV : IsAmpleLB (A.pull (redι Z)) := hA.pull_of_isClosedImmersion _
  refine (GlobalTheory.T.twistedPowerHigherCohomVanishing_pullback_iff_pushforward (redι Z) A N hA.isLB hN G).1 ?_
  refine TwistConeVanishing.of_generic k (redι Z ≫ f)
    (ProjSpace.isProjOver_comp_of_isClosedImmersion _ hf) _ _ hAV (hpe Z hZ) G ?_
  intro E hE hη
  haveI := hE
  have hE' : IsFiniteQC ((Scheme.Modules.pushforward (redι Z)).obj E) :=
    ProperFinite.isFiniteQC_pushforward (redι Z) hAV E
  refine (GlobalTheory.T.twistedPowerHigherCohomVanishing_pullback_iff_pushforward (redι Z) A N hA.isLB hN E).2 (hsmall _ hE' ?_)
  have hsub := GlobalTheory.T.support_pushforward_subset_image (redι Z) E
  refine ⟨hsub.trans ((Set.image_subset_range _ _).trans (range_redι Z).le), fun hle => hη ?_⟩
  have hηZ : (redι Z) (genericPoint (Scheme.IdealSheafData.vanishingIdeal Z).subscheme) ∈ (Z : Set X) :=
    (range_redι Z).le ⟨_, rfl⟩
  obtain ⟨y, hy, hyη⟩ := hsub (hle hηZ)
  rwa [(redι Z).isClosedEmbedding.injective hyη] at hy
end GlobalTheory
