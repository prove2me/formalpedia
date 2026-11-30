-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.contDiffAt_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:58:03.028858+00:00
-- url     : https://prove2.me/submissions/c47455f0-26e0-4fd1-9f0c-4d2818adc85a

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
import Theorems.hex_0e.hex_73.Thm_PositivityTheory_Xgp_an_conj_hasFDerivAt_lim
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.an_conj
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Xgp.an_conj
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {f : ℝ → E → ℝ} {g : E → ℝ} (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ U, ContDiffAt ℝ ∞ (f t) z)
    (h0 : TendstoLocallyUniformlyOn f g (𝓝[>] 0) U)
    (h1 : TendstoLocallyUniformlyOn (fun t => fderiv ℝ (f t)) (fderiv ℝ g) (𝓝[>] 0) U)
    (h2 : TendstoLocallyUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (f t))) (fderiv ℝ (fderiv ℝ g)) (𝓝[>] 0) U)
    {z : E} (hz : z ∈ U) : ContDiffAt ℝ 2 g z := by
  have d0 : ∀ y ∈ U, DifferentiableAt ℝ g y := fun y hy =>
    (hasFDerivAt_lim hU (hf.mono fun t ht z hz => (ht z hz).differentiableAt (by simp)) h0 h1 hy).differentiableAt
  have d1 : ∀ y ∈ U, DifferentiableAt ℝ (fderiv ℝ g) y := fun y hy =>
    (hasFDerivAt_lim hU (hf.mono fun t ht z hz =>
      ((ht z hz).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)) h1 h2 hy).differentiableAt
  have c2 : ContinuousOn (fderiv ℝ (fderiv ℝ g)) U := by
    refine h2.continuousOn (hf.mono fun t ht z hz => ?_).frequently
    exact ((((ht z hz).fderiv_right (m := 1) (by norm_cast)).fderiv_right (m := 0)
      (by norm_num)).continuousAt).continuousWithinAt
  have e1 : ContDiffOn ℝ 1 (fderiv ℝ g) U := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨fun y hy => (d1 y hy).differentiableWithinAt, by simp, contDiffOn_zero.2 c2⟩
  have e2 : ContDiffOn ℝ 2 g U := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨fun y hy => (d0 y hy).differentiableWithinAt, by simp, e1⟩
  exact e2.contDiffAt (hU.mem_nhds hz)
end PositivityTheory.Xgp.an_conj
