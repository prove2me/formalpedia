-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SmoothExt.exists_localLeftInverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:38:14.006641+00:00
-- url     : https://prove2.me/submissions/eeb1ff1d-16ad-4da5-8cb6-33a16e2e93b9

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_cd.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothFunctionAsDegreeZeroMetric
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Manifold
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
open GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
theorem _root_.solution {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {a : E → F} {y₀ : E} (ha : AnalyticAt ℂ a y₀) (hk : (fderiv ℂ a y₀).ker = ⊥) :
    ∃ r : F → E, (∀ᶠ w in 𝓝 (a y₀), AnalyticAt ℂ r w) ∧ r (a y₀) = y₀ ∧
      ∀ᶠ y in 𝓝 y₀, r (a y) = y := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  haveI : CompleteSpace F := FiniteDimensional.complete ℂ F
  have hT : HasFDerivAt a (fderiv ℂ a y₀) y₀ := ha.differentiableAt.hasFDerivAt
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    ((fderiv ℂ a y₀ : E →L[ℂ] F) : E →ₗ[ℂ] F) hk
  let Lc : F →L[ℂ] E := LinearMap.toContinuousLinearMap L
  have hLT : Lc.comp (fderiv ℂ a y₀) = ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) := by
    ext v
    exact LinearMap.congr_fun hL v
  have hψ : AnalyticAt ℂ (fun y => Lc (a y)) y₀ := Lc.analyticAt _ |>.comp ha
  have hd : HasFDerivAt (fun y => Lc (a y))
      ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) y₀ := by
    rw [← hLT]
    exact Lc.hasFDerivAt.comp y₀ hT
  have hc : ContDiffAt ℂ ω (fun y => Lc (a y)) y₀ := hψ.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hg := hc.to_localInverse hd hn
  refine ⟨fun w => hc.localInverse hd hn (Lc w), ?_, hc.localInverse_apply_image hd hn,
    (hc.hasStrictFDerivAt' hd hn).eventually_left_inverse⟩
  have hga : AnalyticAt ℂ (hc.localInverse hd hn) (Lc (a y₀)) := hg.analyticAt
  have ht : Filter.Tendsto Lc (𝓝 (a y₀)) (𝓝 (Lc (a y₀))) := Lc.continuous.tendsto _
  filter_upwards [ht.eventually hga.eventually_analyticAt] with w hw
  exact hw.comp (Lc.analyticAt w)
end GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
