-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.chart_levi_sqDiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:54:52.940179+00:00
-- url     : https://prove2.me/submissions/23fa7b31-631a-4006-8c6c-b5432f802e0c

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SemipositiveLeviOfLogMetricStatement
import Definitions.hex_59.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformLeviPositivityOnChartsStatement
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_b7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightDominatesEventuallyStatement
import Definitions.hex_d4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedLeviLowerBoundEventuallyStatement
import Definitions.hex_7b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AmpleOnGenericFibreOfSemipositiveStatement
import Definitions.hex_66.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefOnFibresAddNonnegStatement
import Definitions.hex_7c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightBoundFullIntersectionSystem
import Theorems.hex_a1.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_MuPos_contDiffAt_logH
import Theorems.hex_6d.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_MuPos_levi_const_mul
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open MuPos
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution (D : ComponentData II Ψ K J Ω W) (A : HermLine J) (hA : IsSmoothHerm A)
    (a : Fin D.nCharts) (p : ℕ) (t : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) (ht : ‖t‖ ≤ 1 / 2) (v : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) :
    levi (fun s => Real.log ((sqDiv A D.A' p).h ((D.chart a).γ s))) t v =
      2 * levi (fun s => Real.log (A.h ((D.chart a).γ s))) t v -
        p * levi (fun s => Real.log (D.A'.h ((D.chart a).γ s))) t v := by
  have hb : t ∈ Metric.ball (0 : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith
  have hγ : AnalyticAt ℂ (D.chart a).γ t := (D.chart a).analytic t hb
  have hz : ∀ k, ∃ i, (D.chart a).γ t ⟨k, i⟩ ≠ 0 := ((D.chart a).mem t hb).1
  have h1 := contDiffAt_logH hA hγ hz
  have h2 := contDiffAt_logH D.A'_pos.1 hγ hz
  have hE : (fun s => Real.log ((sqDiv A D.A' p).h ((D.chart a).γ s))) =ᶠ[𝓝 t]
      fun s => 2 * Real.log (A.h ((D.chart a).γ s)) + (-(p : ℝ)) * Real.log (D.A'.h ((D.chart a).γ s)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hb] with s hs
    have hzs : ∀ k, ∃ i, (D.chart a).γ s ⟨k, i⟩ ≠ 0 := ((D.chart a).mem s hs).1
    have p1 := A.pos _ hzs
    have p2 := D.A'.pos _ hzs
    show Real.log (A.h _ ^ 2 * (D.A'.h _ ^ p)⁻¹) = _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [ReciprocityTheory.AnForm.levi_congr hE v, ReciprocityTheory.AnForm.levi_add_smul _ (contDiffAt_const.mul h1) h2,
    levi_const_mul _ h1]
  ring
end GlobalTheory.CompanionTheory.Ar.Cusp
