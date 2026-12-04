-- Prove2me | solution 1 for GlobalTheory.T.pointCarriesFrameFlags_transfer_between_flag_bundles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:40:33.512238+00:00
-- url     : https://prove2.me/submissions/a6990241-7e19-45c5-8275-13aaeb58a1d5

import Mathlib
import Definitions.hex_f9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundles
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_31.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundlesStatement
import Theorems.hex_31.hex_dc.Thm_GlobalTheory_FlagBundle_Bears_transfer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (ι : Type) [Fintype ι] (m : ι → ℕ) (X Y₁ Y₂ : Var F) (Eb : Fr (ratOf X) m 0) (S₁ : Fr (ratOf Y₁) m m) (φ₁ : X.Fn →ₐ[F] Y₁.Fn) (f₁ : Y₁.X ⟶ X.X) (S₂ : Fr (ratOf Y₂) m m) (φ₂ : X.Fn →ₐ[F] Y₂.Fn) (f₂ : Y₂.X ⟶ X.X), Reps Eb S₁ φ₁ f₁ → Reps Eb S₂ φ₂ f₂ → ∀ (K : Type) [Field K] (p : Sp K ⟶ Y₁.X) (q : Sp K ⟶ Y₂.X), p ≫ f₁ = q ≫ f₂ → ∀ A ∈ Eb.S ((p ≫ f₁) (IsLocalRing.closedPoint K)), ∀ B ∈ Eb.S ((p ≫ f₁) (IsLocalRing.closedPoint K)), ∀ h h' : Mat m K, Bears S₁ φ₁ A h p → Bears S₁ φ₁ B h' p → Bears S₂ φ₂ B h' q → Bears S₂ φ₂ A h q := by
  first | exact @GlobalTheory.FlagBundle.Bears.transfer | exact GlobalTheory.FlagBundle.Bears.transfer | (intros; apply GlobalTheory.FlagBundle.Bears.transfer <;> assumption)
end _root_.GlobalTheory.T
