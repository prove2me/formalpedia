-- Prove2me | solution 1 for GlobalTheory.TorsionZero.eq_zero_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:06:41.670805+00:00
-- url     : https://prove2.me/submissions/fb9d300e-c861-4000-a052-e376d42f4bfa

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Theorems.hex_b4.hex_f2.Thm_GlobalTheory_TorsionZero_genericPoint_mem
import Theorems.hex_cc.hex_84.Thm_GlobalTheory_TorsionZero_exists_chart_pow
import Theorems.hex_11.hex_0b.Thm_GlobalTheory_TorsionZero_eq_of_gr_eq
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_basicOpen_le_nonzeroLocus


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
variable {K : Type} [Field K] {X : Scheme.{0}} (p : X ⟶ Sp K) {L : LB X}
  {R : Type} [CommRing R] [Algebra K R] {𝒜 : ℕ → Submodule K R}
  (Φ : ∀ e : ℕ, (lbPow L e).Sec ≃ 𝒜 e)
  (ρ : ∀ j : PUnit → L.ι, R →+* Γ(X, (lbPow L 0).U j))
namespace GlobalTheory.TorsionZero
theorem _root_.solution [IsIntegral X] (hL : L.IsLB)
    (hρ : ∀ j e (s : (lbPow L e).Sec), ρ j (Φ e s) = s.f j) {e : ℕ} (s : (lbPow L e).Sec)
    (h : genericPoint X ∉ Out.nonzeroLocus s) : (Φ e s : R) = 0 := by
  obtain ⟨k, hk⟩ := exists_chart_pow hL (genericPoint X)
  refine eq_of_gr_eq Φ ρ hρ k hk e _ (Subtype.prop _) _ (zero_mem _) (congrArg _ ?_)
  rw [hρ, map_zero]
  refine (basicOpen_eq_bot_iff (s.f k)).1 (le_bot_iff.1 fun y hy => ?_)
  exact absurd (genericPoint_mem (basicOpen_le_nonzeroLocus s k hy)) h
end GlobalTheory.TorsionZero
