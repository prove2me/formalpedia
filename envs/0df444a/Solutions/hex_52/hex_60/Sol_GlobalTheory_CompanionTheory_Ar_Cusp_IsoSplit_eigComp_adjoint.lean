-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit.eigComp_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:48:40.194974+00:00
-- url     : https://prove2.me/submissions/538e741f-641c-4df2-ada2-c9a86e3201a0

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_38.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomialStatement
import Definitions.hex_bd.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentSpanRelIndexCriterion
import Theorems.hex_54.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_sum_right
import Theorems.hex_98.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_sum_left
import Theorems.hex_fc.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_exists_ext
import Theorems.hex_e5.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_comp_ne
import Theorems.hex_ea.hex_dd.Thm_GlobalTheory_CompanionTheory_Relay_riemann_lattice_eigen_projection
import Theorems.hex_9b.hex_07.Thm_GlobalTheory_T_riemann_lattice_eigen_projection
import Theorems.hex_6c.hex_20.Thm_LevelTowerAlt_ip_sum_left
import Theorems.hex_7e.hex_2e.Thm_LevelTowerAlt_ip_sum_right
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
theorem _root_.solution (s : 𝓞 E →+* ℂ) (x y : Fin g → ℂ) :
    R.ip x (eigComp R.B s y) = R.ip (eigComp R.B s x) y := by
  obtain ⟨-, -, h1, h2, h3⟩ := GlobalTheory.T.riemann_lattice_eigen_projection E g Λ Unit R
  obtain ⟨t₀, ht₀⟩ := exists_ext s
  have hl : R.ip x (eigComp R.B s y) = R.ip (eigComp R.B s x) (eigComp R.B s y) := by
    calc R.ip x (eigComp R.B s y)
        = R.ip (∑ t : E →+* ℂ, eigComp R.B (t.comp (algebraMap (𝓞 E) E)) x) (eigComp R.B s y) := by rw [h2 x]
      _ = ∑ t : E →+* ℂ, R.ip (eigComp R.B (t.comp (algebraMap (𝓞 E) E)) x) (eigComp R.B s y) := ip_sum_left R _ _ _
      _ = R.ip (eigComp R.B (t₀.comp (algebraMap (𝓞 E) E)) x) (eigComp R.B s y) :=
        Finset.sum_eq_single t₀ (fun t _ ht => h3 _ _ (comp_ne ht₀ ht) _ ((h1 _).1 x) _ ((h1 _).1 y))
          (fun h => absurd (Finset.mem_univ _) h)
      _ = R.ip (eigComp R.B s x) (eigComp R.B s y) := by rw [ht₀]
  have hr : R.ip (eigComp R.B s x) y = R.ip (eigComp R.B s x) (eigComp R.B s y) := by
    calc R.ip (eigComp R.B s x) y
        = R.ip (eigComp R.B s x) (∑ t : E →+* ℂ, eigComp R.B (t.comp (algebraMap (𝓞 E) E)) y) := by rw [h2 y]
      _ = ∑ t : E →+* ℂ, R.ip (eigComp R.B s x) (eigComp R.B (t.comp (algebraMap (𝓞 E) E)) y) := ip_sum_right R _ _ _
      _ = R.ip (eigComp R.B s x) (eigComp R.B (t₀.comp (algebraMap (𝓞 E) E)) y) :=
        Finset.sum_eq_single t₀ (fun t _ ht => h3 _ _ (comp_ne ht₀ ht).symm _ ((h1 _).1 x) _ ((h1 _).1 y))
          (fun h => absurd (Finset.mem_univ _) h)
      _ = R.ip (eigComp R.B s x) (eigComp R.B s y) := by rw [ht₀]
  rw [hl, hr]
end GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
