-- Prove2me | solution 1 for GlobalTheory.TorsionZero.finite_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:53:27.214055+00:00
-- url     : https://prove2.me/submissions/609531ee-b2da-4e88-9f78-c2ca40d852f5

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.TorsionZero
namespace GlobalTheory.TorsionZero
theorem _root_.solution {G : Type} [CommGroup G] {k : ℕ} (h : Nat.card {x : G // x ^ k = 1} ≠ 0) (b : G) :
    {x : G | x ^ k = b}.Finite := by
  have : Finite {x : G // x ^ k = 1} := Nat.finite_of_card_ne_zero h
  rcases Set.eq_empty_or_nonempty {x : G | x ^ k = b} with h0 | ⟨y, hy⟩
  · rw [h0]
    exact Set.finite_empty
  · refine (Set.finite_range fun x : {x : G // x ^ k = 1} => x.1 * y).subset fun x hx => ?_
    refine ⟨⟨x * y⁻¹, ?_⟩, by simp⟩
    rw [mul_pow, inv_pow, show x ^ k = b from hx, show y ^ k = b from hy, mul_inv_cancel]
end GlobalTheory.TorsionZero
