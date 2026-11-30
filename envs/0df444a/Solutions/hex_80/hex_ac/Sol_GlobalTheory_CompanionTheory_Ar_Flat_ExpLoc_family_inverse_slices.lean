-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc.family_inverse_slices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:43:24.992838+00:00
-- url     : https://prove2.me/submissions/5407b70a-aaaf-4ff6-9620-4128b64eb896

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalHolomorphicExponentialChartStatement
import Definitions.hex_2d.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantStatement
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealSheafComapIdealAffineOpenOfIsAffine
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToOfComponents
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_38.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyExponentialLocally
import Theorems.hex_73.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocalLog_iter_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.iter_zero
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
open scoped ContDiff
variable {n g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
theorem _root_.solution (b₀ : Fin n → ℂ) (L Λ : (Fin n → ℂ) × (Fin g → ℂ) → (Fin g → ℂ))
    (hΛ : AnalyticAt ℂ Λ (b₀, 0))
    (h0 : ∀ᶠ b in 𝓝 b₀, L (b, 0) = 0 ∧
      HasFDerivAt (fun s => L (b, s)) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0)
    (h1 : ∀ᶠ p in 𝓝 ((b₀, 0) : (Fin n → ℂ) × (Fin g → ℂ)), L (p.1, Λ p) = p.2)
    (h2 : ∀ᶠ p in 𝓝 ((b₀, 0) : (Fin n → ℂ) × (Fin g → ℂ)), Λ (p.1, L p) = p.2) :
    ∀ᶠ b in 𝓝 b₀, Λ (b, 0) = 0 ∧
      HasFDerivAt (fun z => Λ (b, z)) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0 := by
  have ht : Tendsto (fun b : Fin n → ℂ => ((b, 0) : (Fin n → ℂ) × (Fin g → ℂ))) (𝓝 b₀) (𝓝 (b₀, 0)) :=
    (Continuous.prodMk continuous_id continuous_const).tendsto b₀
  have hΛev : ∀ᶠ p in 𝓝 ((b₀, 0) : (Fin n → ℂ) × (Fin g → ℂ)), AnalyticAt ℂ Λ p := hΛ.eventually_analyticAt
  filter_upwards [h0, ht.eventually h2, ht.eventually hΛev, ht.eventually h1.eventually_nhds] with b hb hb2 hbA hb1
  have hz : Λ (b, 0) = 0 := by
    have : Λ (b, L (b, 0)) = 0 := hb2
    rwa [hb.1] at this
  refine ⟨hz, ?_⟩
  have hcont : ContinuousAt (fun z => Λ (b, z)) 0 :=
    ContinuousAt.comp (f := fun z : Fin g → ℂ => ((b, z) : (Fin n → ℂ) × (Fin g → ℂ))) hbA.continuousAt
      (Continuous.prodMk continuous_const continuous_id).continuousAt
  have hd : HasFDerivAt (fun s => L (b, s))
      ((ContinuousLinearEquiv.refl ℂ (Fin g → ℂ) : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ)) : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ))
      ((fun z => Λ (b, z)) 0) := by
    simp only [hz]
    exact hb.2
  have hev : ∀ᶠ y in 𝓝 (0 : Fin g → ℂ), L (b, Λ (b, y)) = y := by
    have hc2 : Tendsto (fun z : Fin g → ℂ => ((b, z) : (Fin n → ℂ) × (Fin g → ℂ))) (𝓝 0) (𝓝 (b, 0)) :=
      (Continuous.prodMk continuous_const continuous_id).tendsto 0
    exact hc2.eventually hb1
  exact HasFDerivAt.of_local_left_inverse hcont hd hev
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
