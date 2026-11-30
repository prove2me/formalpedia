-- Prove2me | solution 1 for CoverDenseAlt.Met.exists_rho_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:10:32.210588+00:00
-- url     : https://prove2.me/submissions/ecfa6885-2302-4fdb-bc2f-d166a08c3904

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
variable {W Λ : Type} [Fintype Λ] (f : Λ → W → ℝ)
namespace CoverDenseAlt.Met
theorem _root_.solution {w : W} (h : ∃ l, 0 < f l w) : ∃ l, 0 < rho f l w := by
  obtain ⟨l₀, h₀⟩ := h
  have : Nonempty Λ := ⟨l₀⟩
  obtain ⟨l, hl⟩ := Finite.exists_max fun l => f l w
  refine ⟨l, lt_max_of_lt_right ?_⟩
  have h1 : ∑ m, f m w ≤ (Fintype.card Λ : ℝ) * f l w := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun m => f m w) (f l w) fun m _ => hl m
    rwa [nsmul_eq_mul] at this
  have := hl l₀
  linarith
end CoverDenseAlt.Met
