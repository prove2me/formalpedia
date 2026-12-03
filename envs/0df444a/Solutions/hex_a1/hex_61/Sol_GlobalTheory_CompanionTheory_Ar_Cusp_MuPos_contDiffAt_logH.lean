-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.MuPos.contDiffAt_logH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T02:49:34.9416+00:00
-- url     : https://prove2.me/submissions/b530cd30-bbd2-4038-b630-db090e7ebdcb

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
import Theorems.hex_45.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_MuPos_isOpen_blockNonzero
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_6d.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isOpen_blockNonzero_b6467971d889
import Theorems.hex_10.hex_60.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isOpen_blockNonzero_764161bc1d35
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_e8.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isOpen_blockNonzero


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
theorem _root_.solution {A : HermLine J} (hA : IsSmoothHerm A) {n : ℕ}
    {g : (Fin n → ℂ) → (Σ k, J k) → ℂ} {t : Fin n → ℂ} (hg : AnalyticAt ℂ g t)
    (hz : ∀ k, ∃ i, g t ⟨k, i⟩ ≠ 0) : ContDiffAt ℝ 2 (fun s => Real.log (A.h (g s))) t := by
  have h1 : ContDiffAt ℝ 2 A.h (g t) :=
    ((hA.contDiffAt (isOpen_blockNonzero.mem_nhds hz)).of_le (by norm_cast))
  have h2 : ContDiffAt ℝ 2 g t := hg.restrictScalars.contDiffAt
  exact (h1.comp t h2).log (A.pos _ hz).ne'
end GlobalTheory.CompanionTheory.Ar.Cusp.MuPos
