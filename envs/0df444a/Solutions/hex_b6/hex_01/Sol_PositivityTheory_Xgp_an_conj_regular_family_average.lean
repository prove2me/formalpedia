-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.regular_family_average
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:58:08.129382+00:00
-- url     : https://prove2.me/submissions/5d8258d9-6159-4882-8ade-c1133e45faa6

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
import Theorems.hex_96.hex_8a.Thm_PositivityTheory_Xgp_an_conj_tu_avg
import Theorems.hex_cd.hex_fd.Thm_PositivityTheory_Xgp_an_conj_fderiv_avg
import Theorems.hex_75.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_contDiffAt_of_smoothOn
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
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
theorem _root_.solution {A : FinHolAtlas e X} {s : X → X → ℂ} {ph : X → ℝ} {f g : ℝ → X → ℝ}
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.Smooth (f t)) (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.Smooth (g t))
    (h1 : IsRegFamilyC2 A s ph f) (h2 : IsRegFamilyC2 A s ph g) :
    IsRegFamilyC2 A s ph fun t y => (f t y + g t y) / 2 := by
  intro j K hKs hK
  obtain ⟨a0, a1, a2⟩ := h1 j K hKs hK
  obtain ⟨b0, b1, b2⟩ := h2 j K hKs hK
  have hO := (A.chart j).open_target
  have e0 : ∀ t, ∀ y ∈ (A.chart j).target, ((fun y => (f t y + g t y) / 2) ∘ (A.chart j).symm) y =
      (1 / 2 : ℝ) • ((f t ∘ (A.chart j).symm) y + (g t ∘ (A.chart j).symm) y) := by
    intro t y _
    simp only [Function.comp_apply, smul_eq_mul]; ring
  have sm : ∀ u : X → ℝ, A.Smooth u → ∀ y ∈ (A.chart j).target, ContDiffAt ℝ ∞ (u ∘ (A.chart j).symm) y :=
    fun u hu y hy => GlobalTheory.CompanionTheory.Ar.Giv.contDiffAt_of_smoothOn isOpen_univ hu j hy trivial
  have e1 := fun t (hf : A.Smooth (f t)) (hg : A.Smooth (g t)) => fderiv_avg hO
    (fun y hy => (sm _ hf y hy).differentiableAt (by simp))
    (fun y hy => (sm _ hg y hy).differentiableAt (by simp)) (e0 t)
  have e2 := fun t (hf : A.Smooth (f t)) (hg : A.Smooth (g t)) => fderiv_avg hO
    (fun y hy => ((sm _ hf y hy).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp))
    (fun y hy => ((sm _ hg y hy).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)) (e1 t hf hg)
  refine ⟨tu_avg a0 b0 (Eventually.of_forall fun t y hy => e0 t y (hKs hy).1), tu_avg a1 b1 ?_, tu_avg a2 b2 ?_⟩
  · filter_upwards [hf, hg] with t hf hg y hy using e1 t hf hg y (hKs hy).1
  · filter_upwards [hf, hg] with t hf hg y hy using e2 t hf hg y (hKs hy).1
end PositivityTheory.Xgp.an_conj
