-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BlockRatio.exists_unit_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:11:30.055476+00:00
-- url     : https://prove2.me/submissions/b3e52347-9d46-46de-bd1b-3adb8f5290ab

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_00.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBound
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BlockRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.BlockRatio
theorem _root_.solution {p : Cpt ξ} (hinj : Function.Injective (genMap ξ p)) {s : Ω} (h : unitAt ξ p s) :
    ∃ e : X.presheaf.stalk p.1, IsUnit e ∧ genMap ξ p e = s := by
  obtain ⟨h0, ⟨e, rfl⟩, ⟨e', he'⟩⟩ := h
  refine ⟨e, IsUnit.of_mul_eq_one e' (hinj ?_), rfl⟩
  rw [map_mul, he', mul_inv_cancel₀ h0, map_one]
end GlobalTheory.CompanionTheory.Ar.BlockRatio
