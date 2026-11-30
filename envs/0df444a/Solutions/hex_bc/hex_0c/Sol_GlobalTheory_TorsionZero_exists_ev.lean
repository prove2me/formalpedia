-- Prove2me | solution 1 for GlobalTheory.TorsionZero.exists_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:06:44.054684+00:00
-- url     : https://prove2.me/submissions/0ff68217-5176-4f17-b286-136e65a92b15

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Theorems.hex_5e.hex_c6.Thm_GlobalTheory_TorsionZero_val_res
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_TorsionZero_val_const
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_78.hex_b7.Thm_GlobalTheory_TorsionZero_val_ne_zero_iff
import Theorems.hex_cc.hex_84.Thm_GlobalTheory_TorsionZero_exists_chart_pow
import Theorems.hex_13.hex_18.Thm_GlobalTheory_mem_nonzeroLocus_iff_basicOpen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (hL : L.IsLB) (hρc : ∀ j a, ρ j (algebraMap K R a) = constFn p _ a)
    (hρ : ∀ j e (s : (lbPow L e).Sec), ρ j (Φ e s) = s.f j) (z : Sp K ⟶ X) (hz : z ≫ p = 𝟙 _) :
    ∃ ev : R →ₐ[K] K, (∀ e (s : (lbPow L e).Sec), ev (Φ e s) ≠ 0 ↔ ⊤ ≤ z ⁻¹ᵁ Out.nonzeroLocus s) ∧
      ∀ e (s t : (lbPow L e).Sec) (V : X.Opens) (hV : ⊤ ≤ z ⁻¹ᵁ V) (r : Γ(X, V)),
        (∀ k, resG X (inf_le_right : V ⊓ (lbPow L e).U k ≤ _) (s.f k) =
          resG X inf_le_left r * resG X inf_le_right (t.f k)) →
        ev (Φ e s) = val z V hV r * ev (Φ e t) := by
  obtain ⟨k, hk⟩ := exists_chart_pow hL (z (default : PrimeSpectrum K))
  have hk' := (top_le_iff z _).2 hk
  refine ⟨{ (val z _ hk').comp (ρ k) with
    commutes' := fun a => (congrArg (val z _ hk') (hρc k a)).trans (val_const p z hz _ _ a) },
    fun e s => ?_, fun e s t V hV r h => ?_⟩
  · change val z _ hk' (ρ k (Φ e s)) ≠ 0 ↔ _
    rw [hρ]
    refine (val_ne_zero_iff z _ hk' _).trans ((top_le_iff z _).trans (Iff.trans ?_ (top_le_iff z _).symm))
    exact (mem_nonzeroLocus_iff_basicOpen s (k := k) hk).symm
  · change val z _ hk' (ρ k (Φ e s)) = _ * val z _ hk' (ρ k (Φ e t))
    rw [hρ, hρ]
    have hW : ⊤ ≤ z ⁻¹ᵁ (V ⊓ (lbPow L e).U k) := (top_le_iff z _).2 ⟨(top_le_iff z _).1 hV, hk⟩
    have h1 := congrArg (val z _ hW) (h k)
    rw [map_mul] at h1
    exact (val_res z _ hW hk' _).symm.trans (h1.trans
      (congrArg₂ (· * ·) (val_res z _ hW hV _) (val_res z _ hW hk' _)))
end GlobalTheory.TorsionZero
