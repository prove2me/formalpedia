-- Prove2me | solution 1 for GlobalTheory.T.not_isUnit_offDiagonal_transition_on_commonSection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:38:16.949667+00:00
-- url     : https://prove2.me/submissions/899409f9-f4a8-4196-94d5-37668ee73487

import Mathlib
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotIsUnitOffDiagonalTransitionOnCommonSection
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_27.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotIsUnitOffDiagonalTransitionOnCommonSectionStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_70.hex_4b.Thm_GlobalTheory_FlagPush_not_unitAt_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (X Y : Var F) (ι : Type) [Fintype ι] (m : ι → ℕ) (E : Fr (ratOf X) m 0) (E' : Fr (ratOf Y) m m) (φ : X.Fn →ₐ[F] Y.Fn) (f : Y.X ⟶ X.X), Refines E E' φ f → ∀ W : Dbl Y, (∀ u : X.Fn, W.α₁ (φ u) = W.α₂ (φ u)) → ∀ (τ : ι) (a b : Fin (m τ)), a ≠ b → ∀ y : Y.X, ∀ A ∈ E'.S y, ¬ UnitAt (W.δ y) ((A.map W.α₁ * (A.map W.α₂)⁻¹) τ a b) := by
  first | exact @GlobalTheory.FlagPush.not_unitAt_section | exact GlobalTheory.FlagPush.not_unitAt_section | (intros; apply GlobalTheory.FlagPush.not_unitAt_section <;> assumption)
end _root_.GlobalTheory.T
