-- Prove2me | solution 1 for CoverDenseAlt.Met.exists_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:11:50.731516+00:00
-- url     : https://prove2.me/submissions/1a4f258d-755b-45a0-b4fd-4b0dd043adab

import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_ae.hex_60.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_RhoEventually

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Met
open GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace CoverDenseAlt.Met
theorem _root_.solution {w : (Σ k, J k) → ℂ} (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) :
    ∃ c, (∀ k, w ⟨k, c k⟩ ≠ 0) ∧ chi c w = 1 := by
  have h : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0 ∧ ‖fun i : J k => w ⟨k, i⟩‖ = ‖w ⟨k, i⟩‖ := by
    intro k
    obtain ⟨i₀, h₀⟩ := hw k
    have : Nonempty (J k) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i : J k => ‖w ⟨k, i⟩‖
    refine ⟨i, norm_pos_iff.1 ((norm_pos_iff.2 h₀).trans_le (hi i₀)), le_antisymm ?_ ?_⟩
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi
    · exact norm_le_pi_norm (fun i : J k => w ⟨k, i⟩) i
  choose c hc hc' using h
  exact ⟨c, hc, Finset.prod_eq_one fun k _ => by rw [hc', div_self (norm_ne_zero_iff.2 (hc k))]⟩
end CoverDenseAlt.Met
