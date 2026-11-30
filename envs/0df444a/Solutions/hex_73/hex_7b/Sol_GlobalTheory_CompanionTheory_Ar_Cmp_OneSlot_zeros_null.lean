-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot.zeros_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:43:52.022054+00:00
-- url     : https://prove2.me/submissions/01e1c0ca-3f7d-4d08-bf39-3d3be6471150

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_86.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioSameDivisorMultiplicitiesStatement
import Definitions.hex_ec.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionFamilyDefectFormula
import Theorems.hex_d7.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneSlot_evC_zero_iff
import Theorems.hex_68.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneSlot_not_flat_form
import Theorems.hex_2a.hex_93.Thm_ReciprocityTheory_AnForm_volume_eq_zero_of_locally_in_analytic_zero_set
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_fe.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_eval_poly
import Theorems.hex_63.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_lift_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
open MvPolynomial MeasureTheory Filter Topology Set
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P J : Ideal (MRing ι)} {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
theorem _root_.solution (R : AnLogRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) {s : MRing ι} {a : K → ℕ}
    (hs : IsMultiHomog s a) (hsP : s ∉ P) (j : Fin R.A.n) :
    volume ((R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' {x | evC (R.lift x x) s = 0}) = 0 := by
  apply ReciprocityTheory.AnForm.volume_eq_zero_of_locally_in_analytic_zero_set
  rintro u0 ⟨hu0, -⟩
  set x0 := (R.A.chart j).symm u0 with hx0
  set V := (R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' R.U x0 with hVdef
  have hV : IsOpen V := (R.A.chart j).isOpen_inter_preimage_symm (R.isOpen_U x0)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV u0 ⟨hu0, R.mem_U x0⟩
  set F : (Fin e → ℂ) → ℂ := fun u => evC (R.lift x0 ((R.A.chart j).symm u)) s with hF
  have hFa : AnalyticOnNhd ℂ F V := fun u hu =>
    analyticAt_eval_poly _ fun p => analyticAt_pi_iff.mp (analyticAt_lift_chart R x0 j hu) p
  refine ⟨Metric.ball u0 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball u0 r).isPreconnected, F, hFa.mono hball, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    exact not_flat_form R Ψ hP hΨ hs hsP j Metric.isOpen_ball (fun u hu => (hball hu).1)
      ⟨u0, Metric.mem_ball_self hr⟩ fun u hu => (evC_zero_iff R hs (hball hu).2).mpr (hall u hu)
  · rintro w ⟨⟨-, hw0⟩, hwB⟩
    exact (evC_zero_iff R hs (hball hwB).2).mp hw0
end GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
