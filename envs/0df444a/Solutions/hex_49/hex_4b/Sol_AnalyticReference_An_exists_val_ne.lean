-- Prove2me | solution 1 for AnalyticReference.An.exists_val_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:21:22.861094+00:00
-- url     : https://prove2.me/submissions/c1cbd3dd-7293-4e4b-a519-de3f42bd025b

import Mathlib
import Definitions.hex_b7.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSegreChartFrames
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsInCoordRatioFieldStatement
import Definitions.hex_9f.hex_a2.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtEval
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
namespace AnalyticReference.An
theorem _root_.solution {z : Spec (CommRingCat.of ℂ) ⟶ X} (h : genPt ξ ⤳ centre z) {a : Ω}
    (ha : unitAt ξ ⟨centre z, h⟩ a) : ∃ v : ℂ, v ≠ 0 ∧ ValAt ξ z a v := by
  obtain ⟨ha0, ⟨s, hs⟩, ⟨t, ht⟩⟩ := ha
  have hu : IsUnit s := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (s * t) with h1 | h1
    · exact isUnit_of_mul_isUnit_left h1
    · exfalso
      have h2 := h1.map (genMap ξ ⟨centre z, h⟩)
      rw [map_sub, map_one, map_mul, hs, ht, mul_inv_cancel₀ ha0, sub_self] at h2
      exact not_isUnit_zero h2
  refine ⟨(Scheme.stalkClosedPointTo z).hom s, ?_, h, s, hs, rfl⟩
  exact (hu.map _).ne_zero
end AnalyticReference.An
