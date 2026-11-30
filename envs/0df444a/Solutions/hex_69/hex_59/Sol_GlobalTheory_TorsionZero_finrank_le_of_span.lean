-- Prove2me | solution 1 for GlobalTheory.TorsionZero.finrank_le_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:05:30.223403+00:00
-- url     : https://prove2.me/submissions/2f9e99d0-f4ef-4542-8f2d-17b095884efb

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Theorems.hex_cc.hex_84.Thm_GlobalTheory_TorsionZero_exists_chart_pow
import Theorems.hex_11.hex_0b.Thm_GlobalTheory_TorsionZero_eq_of_gr_eq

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
    (hρc : ∀ j a, ρ j (algebraMap K R a) = constFn p _ a)
    (hρ : ∀ j e (s : (lbPow L e).Sec), ρ j (Φ e s) = s.f j) (e n : ℕ) (s : Fin n → (lbPow L e).Sec)
    (hs : ∀ t : (lbPow L e).Sec, ∃ a : Fin n → K, ∀ j, t.f j = ∑ i, constFn p _ (a i) * (s i).f j) :
    Module.Finite K (𝒜 e) ∧ Module.finrank K (𝒜 e) ≤ n := by
  obtain ⟨k, hk⟩ := exists_chart_pow hL (genericPoint X)
  have hspan : Submodule.span K (Set.range fun i => Φ e (s i)) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨t, rfl⟩ := (Φ e).surjective y
    obtain ⟨a, ha⟩ := hs t
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨a, Subtype.ext ?_⟩
    refine eq_of_gr_eq Φ ρ hρ k hk e _ (Subtype.prop _) _ (Subtype.prop _) (congrArg _ ?_)
    rw [hρ, ha k, Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def, map_mul, hρc, hρ]
    rfl
  refine ⟨Module.Finite.of_fg_top (hspan ▸ Submodule.fg_span (Set.finite_range _)), ?_⟩
  simpa using finrank_le_of_span_eq_top hspan
end GlobalTheory.TorsionZero
