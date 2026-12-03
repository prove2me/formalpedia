-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.MuPos.levi_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T02:49:14.6435+00:00
-- url     : https://prove2.me/submissions/6b225480-4488-48db-89a6-d3ac445b53d5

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
import Theorems.hex_6d.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_MuPos_levi_const_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open GlobalTheory.CompanionTheory.Ar.Cusp.MuPos
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.MuPos
theorem _root_.solution {n : ℕ} {fM fA F : (Fin n → ℂ) → ℝ} {G : (Fin n → ℂ) → ℂ} {t : Fin n → ℂ} {p q : ℝ}
    (hq : q ≠ 0) (hM : ContDiffAt ℝ 2 fM t) (hA : ContDiffAt ℝ 2 fA t) (hG : AnalyticAt ℂ G t)
    (hE : ∀ᶠ s in 𝓝 t, fM s = q * (F s + (G s).re) + p * fA s) (v : Fin n → ℂ) :
    levi fM t v = q * levi F t v + p * levi fA t v := by
  have hRe : ContDiffAt ℝ 2 (fun y => (G y).re) t :=
    Complex.reCLM.contDiff.contDiffAt.comp t (hG.restrictScalars.contDiffAt)
  have hMA : ContDiffAt ℝ 2 (fun y => fM y + (-p) * fA y) t := hM.add (contDiffAt_const.mul hA)
  have hR : ContDiffAt ℝ 2 (fun y => (fM y + (-p) * fA y) + (-q) * (G y).re) t :=
    hMA.add (contDiffAt_const.mul hRe)
  have hF : F =ᶠ[𝓝 t] fun y => q⁻¹ * ((fM y + (-p) * fA y) + (-q) * (G y).re) := by
    filter_upwards [hE] with y hy
    rw [hy]
    field_simp
    ring
  rw [ReciprocityTheory.AnForm.levi_congr hF v, levi_const_mul _ hR, ReciprocityTheory.AnForm.levi_add_smul (-q) hMA hRe,
    ReciprocityTheory.AnForm.levi_add_smul (-p) hM hA, ReciprocityTheory.AnForm.levi_re_analytic hG]
  field_simp
  ring
end GlobalTheory.CompanionTheory.Ar.Cusp.MuPos
