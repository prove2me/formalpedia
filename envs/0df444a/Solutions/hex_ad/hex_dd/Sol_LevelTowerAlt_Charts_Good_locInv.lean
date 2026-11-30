-- Prove2me | solution 1 for LevelTowerAlt.Charts.Good.locInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:19:57.088034+00:00
-- url     : https://prove2.me/submissions/b09ff8a8-2d95-44dd-b3f8-6ca31a85c590

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_eb.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PParametricCircleIntegralAnalytic
import Definitions.hex_98.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviChartRegularityStatementHolds
import Definitions.hex_21.hex_8d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContinuousAtOfHolo
import Theorems.hex_b4.hex_2a.Thm_LevelTowerAlt_Charts_continuousAt_of_holo
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open LevelTowerAlt LevelTowerAlt.Charts
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W} (M : XModel D) {γ : (Fin D.n → ℂ) → (Σ k, J k) → ℂ}
namespace LevelTowerAlt.Charts
namespace Good
theorem _root_.solution (h : Good (mCoordIdeal D.y) γ) {t₀ : Fin D.n → ℂ} (ht : t₀ ∈ ball (0 : Fin D.n → ℂ) 1) :
    ∃ U : Set M.Xc, IsOpen U ∧ M.proj (γ t₀) ∈ U ∧ ∃ ψ : M.Xc → Fin D.n → ℂ,
      (∀ j, AnalyticOnNhd ℂ (ψ ∘ (M.atlas.chart j).symm)
        ((M.atlas.chart j).target ∩ (M.atlas.chart j).symm ⁻¹' U)) ∧
      ∀ x ∈ U, ψ x ∈ ball (0 : Fin D.n → ℂ) 1 ∧ M.proj (γ (ψ x)) = x := by
  obtain ⟨V, T, hV, hm, hT, -, hz⟩ := h.loc t₀ ht
  obtain ⟨U, hU, hx, s, hs, hh⟩ := M.sections (M.proj (γ t₀))
  obtain ⟨c, hc, e⟩ := (M.fibre _ (hs _ hx).1 _ (h.mem _ ht)).1 (hs _ hx).2
  have hs' : ∀ j, AnalyticOnNhd ℂ ((fun x => torusSmul c (s x)) ∘ (M.atlas.chart j).symm)
      ((M.atlas.chart j).target ∩ (M.atlas.chart j).symm ⁻¹' U) := fun j y hy =>
    analyticAt_pi_iff.2 fun p => analyticAt_const.mul (hh p j y hy)
  have hmem : ∀ x ∈ U, torusSmul c (s x) ∈ mcPts (mCoordIdeal D.y) := fun x hx =>
    mcPts_smul D.arith.2.1.2.1 c hc (hs x hx).1
  refine ⟨U ∩ (fun x => torusSmul c (s x)) ⁻¹' V, ContinuousOn.isOpen_inter_preimage
    (fun x hx => (continuousAt_of_holo hs' hx).continuousWithinAt) hU hV, ⟨hx, by rw [mem_preimage, ← e]; exact hm⟩,
    fun x => T (torusSmul c (s x)), fun j y hy => (hT _ hy.2.2).comp_of_eq (hs' j y ⟨hy.1, hy.2.1⟩) rfl,
    fun x hx => ?_⟩
  obtain ⟨h1, c', hc', e'⟩ := hz _ ⟨hx.2, hmem x hx.1⟩
  refine ⟨h1, ?_⟩
  rw [(M.fibre _ (h.mem _ h1) _ (hmem x hx.1)).2 ⟨c', hc', e'⟩,
    ← (M.fibre _ (hs x hx.1).1 _ (hmem x hx.1)).2 ⟨c, hc, rfl⟩, (hs x hx.1).2]
end Good
end LevelTowerAlt.Charts
