-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Patch.isLocAt_of_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:16:56.812984+00:00
-- url     : https://prove2.me/submissions/51503428-7381-468d-954b-6f0f947114b4

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
import Theorems.hex_76.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_ev_eq_genMap
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_stalk_eq_germ_div_of_affine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Patch
theorem _root_.solution [CharZero Ω] {ξ : Sp Ω ⟶ X} {D : X.Opens} (hD : IsAffineOpen D)
    (hη : genPt ξ ∈ D) (A : Subalgebra ℚ Ω) (φ : Γ(X, D) ≃+* A)
    (hφ : ∀ x, (φ x : Ω) = ev ξ D hη x) (q : Ideal A) (t : Cpt ξ) (ht : t.1 ∈ D)
    (hq : ∀ x, φ x ∈ q ↔ t.1 ∉ X.basicOpen x) : IsLocAt A q (regAt ξ t) := by
  intro a
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨r, τ, hrt, hu⟩ := stalk_eq_germ_div_of_affine hD ⟨t.1, ht⟩ b
    refine ⟨φ τ, ?_, ?_⟩
    · rw [hq, not_not, Scheme.mem_basicOpen _ _ _ ht]
      exact hu
    · have : (φ τ : Ω) * genMap ξ t b = φ r := by
        rw [hφ, hφ, ev_eq_genMap ξ hη t ht, ev_eq_genMap ξ hη t ht, mul_comm, ← map_mul]
        exact congrArg _ hrt
      rw [this]
      exact (φ r).2
  · rintro ⟨s, hs, hsa⟩
    obtain ⟨τ, rfl⟩ := φ.surjective s
    obtain ⟨r, hr⟩ := φ.surjective ⟨_, hsa⟩
    have hu : IsUnit (X.presheaf.germ D t.1 ht τ) := by
      have := (not_congr (hq τ)).1 hs
      rw [not_not, Scheme.mem_basicOpen _ _ _ ht] at this
      exact this
    obtain ⟨u, hu⟩ := hu
    have hne : genMap ξ t (X.presheaf.germ D t.1 ht τ) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map (genMap ξ t)).ne_zero
    refine ⟨X.presheaf.germ D t.1 ht r * ↑u⁻¹, ?_⟩
    apply mul_left_cancel₀ hne
    have h1 : (φ τ : Ω) * a = φ r := by rw [hr]
    rw [hφ, hφ, ev_eq_genMap ξ hη t ht, ev_eq_genMap ξ hη t ht] at h1
    rw [h1, ← map_mul, mul_left_comm, ← hu, Units.mul_inv, _root_.mul_one]
end GlobalTheory.CompanionTheory.Ar.SncBase.Patch
