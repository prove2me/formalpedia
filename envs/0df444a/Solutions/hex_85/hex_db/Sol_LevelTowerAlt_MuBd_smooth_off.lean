-- Prove2me | solution 1 for LevelTowerAlt.MuBd.smooth_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:53:04.259111+00:00
-- url     : https://prove2.me/submissions/18a94567-d4c2-4e8a-aba4-9719e00f7e0b

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_d9.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramAtLocalLog
import Definitions.hex_96.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ContDiffAtSqrtQuotNormSq
import Definitions.hex_20.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeMetricFramePropertiesStatement
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
import Definitions.hex_d4.hex_28.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MuPotentialSmoothOffBoundary
import Theorems.hex_85.hex_9b.Thm_LevelTowerAlt_MuBd_det_pos_pair
import Theorems.hex_a1.hex_d9.Thm_LevelTowerAlt_MuBd_local_form
import Theorems.hex_96.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_isOpen_offBd
import Theorems.hex_8b.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_mem_Xo_of_offBd
import Theorems.hex_65.hex_17.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_add_7960d46b8ce3
import Theorems.hex_e9.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_sum_43477de92bb5
import Theorems.hex_62.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_add_a272ea415c83
import Theorems.hex_8f.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_sum_987977a81acd
import Theorems.hex_0d.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_det_e8473d6bbf67
import Theorems.hex_c3.hex_99.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_sandwich_dc9de3cc97af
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
open LevelTowerAlt LevelTowerAlt.MuBd
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements Asymptotics
open scoped ComplexOrder
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)
namespace LevelTowerAlt.MuBd
theorem _root_.solution (Hd : HodgeData D) (a : Fin D.nCharts) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => phMu Hd ((D.chart a).γ t)) (offBd D a) := by
  intro t ht
  have hXo := SncPiece.mem_Xo_of_offBd D ht
  choose l hl using fun τ => (D.h τ).cover _ hXo
  obtain ⟨A, S, hA, hS, -, hev⟩ := local_form D Hd a ht.1 l hl
  have hG := fun τ => MuWeightChartSmooth.contDiffAt_sandwich (hS τ) ((D.h τ).smooth a (l τ) t ht.1 hXo (hl τ))
  have hP := (hev.self_of_nhds hXo).1
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_
    ((hev.and ((SncPiece.isOpen_offBd D a).mem_nhds ht)).mono fun s h =>
      (h.1 (SncPiece.mem_Xo_of_offBd D h.2)).2))
  refine hA.add (ContDiffAt.sum fun τ _ => ContDiffAt.div_const (ContDiffAt.sub ?_ ?_) 2)
  · exact ((Complex.reCLM.contDiff.contDiffAt).comp t (MuWeightChartSmooth.contDiffAt_det (hG τ))).log
      (det_pos_pair D.j_le_N (hP τ)).1.ne'
  · exact ((Complex.reCLM.contDiff.contDiffAt).comp t (MuWeightChartSmooth.contDiffAt_det
      (M := fun s => ((S τ s)ᴴ * (D.h τ).gram (l τ) ((D.chart a).γ s) * S τ s).submatrix
        (headIdx D.j_le_N) (headIdx D.j_le_N)) fun p q => hG τ _ _)).log (det_pos_pair D.j_le_N (hP τ)).2.ne'
end LevelTowerAlt.MuBd
