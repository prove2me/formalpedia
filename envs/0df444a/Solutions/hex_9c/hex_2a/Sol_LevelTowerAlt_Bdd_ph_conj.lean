-- Prove2me | solution 1 for LevelTowerAlt.Bdd.ph_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:03:42.573667+00:00
-- url     : https://prove2.me/submissions/75a8d13b-2d38-4403-8f72-f85ad5d9e490

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_f4.hex_00.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_PotentialChartsRegularBound
import Theorems.hex_3e.hex_3d.Thm_LevelTowerAlt_Bdd_limsup_invol
import Theorems.hex_87.hex_8e.Thm_LevelTowerAlt_Bdd_proj_mem_Yo
import Theorems.hex_55.hex_a2.Thm_LevelTowerAlt_Bdd_relative_weight_projection
import Theorems.hex_d6.hex_cf.Thm_LevelTowerAlt_Bdd_cj_proj
import Theorems.hex_6c.hex_e7.Thm_LevelTowerAlt_Bdd_continuous_cj
import Theorems.hex_0d.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_conj_mem_Xo
import Theorems.hex_7c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_CP_conj_conj_871199f56e31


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
open LevelTowerAlt LevelTowerAlt.Bdd
open Metric Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.Regular
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W} (M : XModel D)
variable {ref : HermLine J} {w : ((Σ k, J k) → ℂ) → ℝ} (P : PotentialCharts M.atlas)
namespace LevelTowerAlt.Bdd
theorem _root_.solution (hL : LogHom D ref.a w) (hr : IsConjInvariantH ref) (hO : ConjOff D w) {z : (Σ k, J k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal D.y)) : ph M ref w (M.proj (conjVec z)) = ph M ref w (M.proj z) := by
  have hi : ∀ x, cj M (cj M x) = x := fun x => by
    obtain ⟨z, hz, rfl⟩ := M.surj x
    rw [cj_proj M hz, cj_proj M (SncPiece.conj_mem hz), SncPiece.conj_conj]
  have hY : ∀ x, cj M x ∈ Yo M ↔ x ∈ Yo M := fun x => by
    obtain ⟨z, hz, rfl⟩ := M.surj x
    rw [cj_proj M hz, proj_mem_Yo M hz, proj_mem_Yo M (SncPiece.conj_mem hz), SncPiece.conj_mem_bd_iff]
  have hg : ∀ x ∈ Yo M, ph0 M ref w (cj M x) = ph0 M ref w x := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := M.surj x
    have hz' : z ∈ D.Xo := ⟨hz, (proj_mem_Yo M hz).1 hx⟩
    have e : ref.h (conjVec z) = ref.h z := hr z
    rw [cj_proj M hz, relative_weight_projection M hL hz', relative_weight_projection M hL (SncPiece.conj_mem_Xo D hz'), hO z hz', e]
  rw [← cj_proj M hz]
  unfold ph
  by_cases h : M.proj z ∈ Yo M
  · rw [if_pos h, if_pos ((hY _).2 h), hg _ h]
  · rw [if_neg h, if_neg fun h' => h ((hY _).1 h'),
      limsup_invol (continuous_cj M) hi (fun x hx => (hY x).2 hx) hg]
end LevelTowerAlt.Bdd
