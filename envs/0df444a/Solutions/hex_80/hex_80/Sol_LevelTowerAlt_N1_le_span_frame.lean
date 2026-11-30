-- Prove2me | solution 1 for LevelTowerAlt.N1.le_span_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:36:49.63147+00:00
-- url     : https://prove2.me/submissions/60971333-b633-4ca6-8efe-e1eda8914199

import Mathlib
import Definitions.hex_99.hex_61.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DeterminantLatticeGradedTensor
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_59.hex_ae.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsUnitOfSum
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Matrix MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt LevelTowerAlt.N1
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}
namespace LevelTowerAlt.N1
theorem _root_.solution {r' : ℕ} {L : Lat ξ V} {U : Submodule Ω V} (hL : L.IsVB r' U) {b : Fin r → V} {p : Cpt ξ}
    (h : L.IsFrameAt b p) : U ≤ Submodule.span Ω (Set.range b) := by
  obtain ⟨U', hpU, b', hspan, hfr⟩ := hL p (Set.mem_univ _)
  rw [← hspan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h1 : b' i ∈ L p := by
    rw [(hfr p (Set.mem_univ _) hpU).2]
    exact Submodule.subset_span ⟨i, rfl⟩
  rw [h.2] at h1
  exact Submodule.span_le_restrictScalars (regAt ξ p) Ω _ h1
end LevelTowerAlt.N1
