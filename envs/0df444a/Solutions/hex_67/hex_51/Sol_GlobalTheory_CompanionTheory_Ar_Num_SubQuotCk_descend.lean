-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T04:55:16.048547+00:00
-- url     : https://prove2.me/submissions/b8befab1-4b3f-451c-858a-f7eb9c7f56c8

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
import Theorems.hex_31.hex_95.Thm_GlobalTheory_T_chart_bundle_base_extension_unique
import Theorems.hex_0e.hex_37.Thm_GlobalTheory_T_chart_bundle_short_exact
import Theorems.hex_ec.hex_22.Thm_GlobalTheory_T_same_generic_base_extension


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
theorem _root_.solution {x : (Σ k, ι k) → Ω} {d : ℕ} {E E' : ChartBundle O (mseg x) N V}
    {i : V₁ →ₗ[Ω] V} {p : V →ₗ[Ω] V₂} {E₁ E₁' : ChartBundle O (mseg x) N₁ V₁}
    {E₂ E₂' : ChartBundle O (mseg x) N₂ V₂} (hS : Setup x d E E' i p E₁ E₁' E₂ E₂')
    {K' : Type} [Fintype K'] [DecidableEq K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
    {z : (Σ k, ι' k) → Ω}
    (hz : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O (joinCoord x z)) d)
    (hb : fnField O (joinCoord x z) = fnField O x)
    {EB E'B : ChartBundle O (mseg (joinCoord x z)) N V}
    {E₁B E₁'B : ChartBundle O (mseg (joinCoord x z)) N₁ V₁}
    {E₂B E₂'B : ChartBundle O (mseg (joinCoord x z)) N₂ V₂}
    (p0 : IsPull O x z E EB) (p0' : IsPull O x z E' E'B)
    (p1 : IsPull O x z E₁ E₁B) (p1' : IsPull O x z E₁' E₁'B)
    (p2 : IsPull O x z E₂ E₂B) (p2' : IsPull O x z E₂' E₂'B)
    (H : Setup (joinCoord x z) d EB E'B i p E₁B E₁'B E₂B E₂'B →
      CkAdd (joinCoord x z) d EB E'B E₁B E₁'B E₂B E₂'B) :
    CkAdd x d E E' E₁ E₁' E₂ E₂' := by
  obtain ⟨hM, hs, h, h'⟩ := hS
  have hS' : Setup (joinCoord x z) d EB E'B i p E₁B E₁'B E₂B E₂'B :=
    ⟨hz, (GlobalTheory.T.chart_bundle_base_extension_unique O Ω K ι x N V E E' K' ι' z EB E'B p0 p0').2.1 hs,
      GlobalTheory.T.chart_bundle_short_exact O Ω K ι x N N₁ N₂ V V₁ V₂ E i p E₁ E₂ h K' ι' z EB E₁B E₂B p0 p1 p2,
      GlobalTheory.T.chart_bundle_short_exact O Ω K ι x N N₁ N₂ V V₁ V₂ E' i p E₁' E₂' h' K' ι' z E'B E₁'B E₂'B p0' p1' p2'⟩
  intro k hk1 hk2 q L Q hQ
  have e := H hS' k hk1 hk2 q (fun j => pullDeg (K' := K') (L j)) Q hQ
  rw [(GlobalTheory.T.same_generic_base_extension O Ω K ι x d hM N V E E' hs K' ι' z hz hb EB E'B p0 p0').1 k hk1 hk2 q L Q hQ,
    (GlobalTheory.T.same_generic_base_extension O Ω K ι x d hM N₁ V₁ E₁ E₁' (sameGeneric_sub hs h h') K' ι' z hz hb E₁B E₁'B
      p1 p1').1 k hk1 hk2 q L Q hQ,
    (GlobalTheory.T.same_generic_base_extension O Ω K ι x d hM N₂ V₂ E₂ E₂' (sameGeneric_quot hs h h') K' ι' z hz hb E₂B E₂'B
      p2 p2').1 k hk1 hk2 q L Q hQ] at e
  exact e
end GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk
