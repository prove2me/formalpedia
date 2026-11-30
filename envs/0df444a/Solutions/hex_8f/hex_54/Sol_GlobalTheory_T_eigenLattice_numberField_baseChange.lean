-- Prove2me | solution 1 for GlobalTheory.T.eigenLattice_numberField_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:39:35.810811+00:00
-- url     : https://prove2.me/submissions/58a8e454-dd94-4190-98ac-ba449ff9d348

import Mathlib
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EigenLatticeNumberFieldBaseChange
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_65.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EigenLatticeNumberFieldBaseChangeStatement
import Theorems.hex_7f.hex_21.Thm_GlobalTheory_CM_eigenLattice_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K K' O : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [CommRing O] (j : K →+* K') (n : ℕ) (Λ : Submodule (𝓞 K) (Fin n → K)) (r : O → Matrix (Fin n) (Fin n) K) (τ : O → K) (c' : Fin n → K'), Λ.FG → (c' ∈ Submodule.span (𝓞 K') ((fun c i => j (c i)) '' {c | c ∈ Λ ∧ ∀ a, (r a).mulVec c = τ a • c}) ↔ c' ∈ Submodule.span (𝓞 K') ((fun c i => j (c i)) '' (Λ : Set (Fin n → K))) ∧ ∀ a, ((r a).map j).mulVec c' = j (τ a) • c') := by
  first | exact @GlobalTheory.CM.eigenLattice_baseChange | exact GlobalTheory.CM.eigenLattice_baseChange | (intros; apply GlobalTheory.CM.eigenLattice_baseChange <;> assumption)
end _root_.GlobalTheory.T
