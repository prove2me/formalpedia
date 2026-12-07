-- Prove2me | solution 1 for GlobalTheory.AnisoMean.setIntegral_eq_zero_of_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:22:26.333778+00:00
-- url     : https://prove2.me/submissions/e355e717-4ab2-4164-80ae-1ee31aea8ca8

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_15.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionUnipotentRadicalInvariantStatement
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_bb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTermsMeanZeroUnipotentRadical
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_7b.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measurableConstSMul_subgroup
import Theorems.hex_b9.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_smulInvariant_subgroup
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AnisoMean
variable {D : D7}
namespace GlobalTheory.AnisoMean
theorem _root_.solution {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (H : Subgroup G) [Countable H] (κ : Measure G) [κ.IsMulLeftInvariant] {𝓝 : Set G}
    (h𝓝 : IsFundamentalDomain H 𝓝 κ) (φ : G → ℂ) (hinv : ∀ (γ : H) (n : G), φ ((γ : G) * n) = φ n)
    (z : G) (hz : ∀ γ : H, z * γ = γ * z) (c : ℂ) (hc : c ≠ 1) (hφ : ∀ n, φ n = c * φ (z * n)) :
    ∫ n in 𝓝, φ n ∂κ = 0 := by
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measurableConstSMul_subgroup H
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.smulInvariant_subgroup H κ
  let e : G ≃ᵐ G := MeasurableEquiv.mulLeft z
  have hmp : MeasurePreserving e κ κ := measurePreserving_mul_left κ z
  have hfd : IsFundamentalDomain H (e '' 𝓝) κ := by
    refine h𝓝.image_of_equiv e.toEquiv (MeasurePreserving.symm e hmp).quasiMeasurePreserving (Equiv.refl _) fun γ x => ?_
    show z * ((γ : G) * x) = (γ : G) * (z * x)
    rw [← mul_assoc, hz γ, mul_assoc]
  have h1 : ∫ n in e '' 𝓝, φ n ∂κ = ∫ n in 𝓝, φ n ∂κ := hfd.setIntegral_eq h𝓝 fun γ n => hinv γ n
  have h2 : ∫ n in e '' 𝓝, φ n ∂κ = ∫ n in 𝓝, φ (z * n) ∂κ :=
    hmp.setIntegral_image_emb e.measurableEmbedding φ 𝓝
  have h3 : ∫ n in 𝓝, φ n ∂κ = c * ∫ n in 𝓝, φ (z * n) ∂κ := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hφ)
  rw [← h2, h1] at h3
  have h4 : (1 - c) * ∫ n in 𝓝, φ n ∂κ = 0 := by rw [sub_mul, one_mul, ← h3, sub_self]
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd (sub_eq_zero.1 h).symm hc
  · exact h
end GlobalTheory.AnisoMean
