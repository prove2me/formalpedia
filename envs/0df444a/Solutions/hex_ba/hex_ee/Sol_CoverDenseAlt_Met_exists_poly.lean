-- Prove2me | solution 1 for CoverDenseAlt.Met.exists_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:46:03.991404+00:00
-- url     : https://prove2.me/submissions/f7244ccd-1c83-4c1c-99d9-0c652f4b4fdf

import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_ae.hex_60.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_RhoEventually
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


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
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {y : (Σ k, J k) → Ω}
namespace CoverDenseAlt.Met
theorem _root_.solution {κ : Type} {x : κ → Ω} {c : κ} {g : Ω} (hg : g ∈ chartRing ℤ x c) :
    ∃ P : MvPolynomial κ ℤ, MvPolynomial.aeval (fun j => x j / x c) P = g := by
  have h : g ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x c) := hg
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  exact h
end CoverDenseAlt.Met
