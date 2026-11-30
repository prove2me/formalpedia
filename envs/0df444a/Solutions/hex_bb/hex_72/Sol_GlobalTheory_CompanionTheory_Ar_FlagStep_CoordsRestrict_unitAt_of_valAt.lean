-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagStep.CoordsRestrict.unitAt_of_valAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:24:08.591684+00:00
-- url     : https://prove2.me/submissions/e08621a0-eb6e-44b7-bf36-a6a53b1e061e

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_02.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AddJFintype
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_7d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexCoordsAdded
import Theorems.hex_a7.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_FlagStep_CoordsRestrict_isUnit_of_local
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagStep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagStep GlobalTheory.CompanionTheory.Ar.FlagStep.CoordsRestrict
variable {X X' : Scheme.{0}} {Ω₀ Ω : Type} [Field Ω₀] [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.FlagStep.CoordsRestrict
theorem _root_.solution {ξ' : Spec (CommRingCat.of Ω) ⟶ X'} {z : Spec (CommRingCat.of ℂ) ⟶ X'}
    (h' : genPt ξ' ⤳ centre z) {a : Ω} {r : ℂ} (hr : r ≠ 0) (hv : ValAt ξ' z a r) :
    unitAt ξ' ⟨centre z, h'⟩ a := by
  obtain ⟨h, s, hs, hr'⟩ := hv
  have hu : IsUnit s := isUnit_of_local (Scheme.stalkClosedPointTo z).hom s (by rw [hr']; exact hr)
  obtain ⟨u, rfl⟩ := hu
  have hinv : genMap ξ' ⟨centre z, h'⟩ ↑u⁻¹ * genMap ξ' ⟨centre z, h'⟩ ↑u = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hne : genMap ξ' ⟨centre z, h'⟩ ↑u ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hinv
    exact zero_ne_one hinv
  refine ⟨?_, ⟨↑u, hs⟩, ⟨↑u⁻¹, ?_⟩⟩
  · rw [← hs]; exact hne
  · rw [← hs]; exact eq_inv_of_mul_eq_one_left hinv
end GlobalTheory.CompanionTheory.Ar.FlagStep.CoordsRestrict
