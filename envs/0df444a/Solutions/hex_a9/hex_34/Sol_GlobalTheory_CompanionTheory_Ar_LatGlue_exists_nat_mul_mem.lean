-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatGlue.exists_nat_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:11.406892+00:00
-- url     : https://prove2.me/submissions/331c5856-55e0-4207-9597-93c50932fe75

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes
import Theorems.hex_cb.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_RegAtMono_unitAt_of_isUnit
import Theorems.hex_7f.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_genMap_germ_eq_stalk_closed
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_stalk_eq_germ_div_of_affine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatGlue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.LatGlue
theorem _root_.solution [CharZero Ω] (hξ : IsCptGen ξ) (W : X.Opens) (hW : IsAffineOpen W) (a : Ω)
    (h : ∀ q : Cpt ξ, q.1 ∈ W → (∀ n : ℕ, n.Prime → ¬ InFibre ξ n q) → a ∈ regAt ξ q) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ W → (m : Ω) * a ∈ regAt ξ q := by
  by_cases hη : genPt ξ ∈ W
  swap
  · exact ⟨1, one_ne_zero, fun q hq => absurd (q.2.mem_open W.2 hq) hη⟩
  let φ : Γ(X, W) →+* Ω := (X.presheaf.germ W (genPt ξ) hη ≫ Scheme.stalkClosedPointTo ξ).hom
  have hφ : ∀ (q : Cpt ξ) (hq : q.1 ∈ W) (s : Γ(X, W)), genMap ξ q (X.presheaf.germ W q.1 hq s) = φ s :=
    fun q hq s => genMap_germ_eq_stalk_closed ξ q W hq hη s
  let D : Ideal Γ(X, W) :=
    { carrier := {s | ∃ t, φ s * a = φ t}
      add_mem' := by
        rintro x y ⟨t, ht⟩ ⟨u, hu⟩
        exact ⟨t + u, by rw [map_add, map_add, add_mul, ht, hu]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c x ⟨t, ht⟩
        exact ⟨c * t, by rw [smul_eq_mul, map_mul, map_mul, _root_.mul_assoc, ht]⟩ }
  by_cases hD : ∃ n : ℕ, n ≠ 0 ∧ (n : Γ(X, W)) ∈ D
  · obtain ⟨n, hn, t, ht⟩ := hD
    refine ⟨n, hn, fun q hq => ?_⟩
    rw [map_natCast] at ht
    rw [ht, ← hφ q hq]
    exact ⟨_, rfl⟩
  exfalso
  let M : Submonoid Γ(X, W) :=
    { carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ (n : Γ(X, W)) = x}
      one_mem' := ⟨1, one_ne_zero, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨n, hn, rfl⟩ ⟨k, hk, rfl⟩
        exact ⟨n * k, mul_ne_zero hn hk, by simp⟩ }
  have hdisj : Disjoint (D : Set Γ(X, W)) M := by
    refine Set.disjoint_left.2 ?_
    rintro _ hx ⟨n, hn, rfl⟩
    exact hD ⟨n, hn, hx⟩
  obtain ⟨Q, hQ, hDQ, hQM⟩ := Ideal.exists_le_prime_disjoint D M hdisj
  let z : PrimeSpectrum Γ(X, W) := ⟨Q, hQ⟩
  have hxW : hW.fromSpec z ∈ W := by
    have := hW.range_fromSpec
    exact (Set.ext_iff.1 this _).1 ⟨z, rfl⟩
  let x : W := ⟨hW.fromSpec z, hxW⟩
  have hxz : hW.primeIdealOf x = z := by
    apply hW.fromSpec.isOpenEmbedding.injective
    exact hW.fromSpec_primeIdealOf x

  have hPD : (hW.primeIdealOf ⟨genPt ξ, hη⟩).asIdeal ≤ D := by
    intro s hs
    refine ⟨0, ?_⟩
    rw [map_zero]
    by_contra hne
    have hφs : φ s ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨genPt ξ, hη⟩ : W)
    have hloc := hW.isLocalization_stalk ⟨genPt ξ, hη⟩
    have hu : IsUnit (algebraMap Γ(X, W) (X.presheaf.stalk (genPt ξ)) s) := by
      obtain ⟨y, hy⟩ := hξ.bij.2 (φ s)⁻¹
      refine IsUnit.of_mul_eq_one y (hξ.bij.1 ?_)
      refine ((Scheme.stalkClosedPointTo ξ).hom.map_mul _ _).trans
        (Eq.trans ?_ ((Scheme.stalkClosedPointTo ξ).hom.map_one).symm)
      rw [hy]
      exact mul_inv_cancel₀ hφs
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk (genPt ξ))
      (hW.primeIdealOf ⟨genPt ξ, hη⟩).asIdeal s).1 hu) hs
  have hspec : genPt ξ ⤳ x.1 := by
    have h1 : hW.primeIdealOf ⟨genPt ξ, hη⟩ ⤳ z :=
      (PrimeSpectrum.le_iff_specializes _ _).1 (hPD.trans hDQ)
    have h2 := h1.map hW.fromSpec.continuous
    rwa [hW.fromSpec_primeIdealOf] at h2
  let q : Cpt ξ := ⟨x.1, hspec⟩
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have hloc := hW.isLocalization_stalk x
  have hunit : ∀ s : Γ(X, W), s ∉ Q → IsUnit (X.presheaf.germ W x.1 x.2 s) := by
    intro s hs
    have : s ∈ (hW.primeIdealOf x).asIdeal.primeCompl := by
      intro h'
      rw [hxz] at h'
      exact hs h'
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x.1)
      (hW.primeIdealOf x).asIdeal s).2 this
  have hchar : ∀ n : ℕ, n.Prime → ¬ InFibre ξ n q := by
    intro n hn hfib
    have hnQ : (n : Γ(X, W)) ∉ Q := fun hmem =>
      Set.disjoint_left.1 hQM hmem ⟨n, hn.ne_zero, rfl⟩
    have := RegAtMono.unitAt_of_isUnit ξ q (hunit _ hnQ)
    rw [hφ q x.2, map_natCast] at this
    exact hfib this
  obtain ⟨g, hg⟩ := h q x.2 hchar
  obtain ⟨r, t, hrt, ht⟩ := stalk_eq_germ_div_of_affine hW x g
  have htD : t ∈ Q := by
    refine hDQ ⟨r, ?_⟩
    rw [← hφ q x.2, ← hφ q x.2, ← hg, mul_comm, ← map_mul]
    exact congrArg (genMap ξ q) hrt
  have := (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x.1)
      (hW.primeIdealOf x).asIdeal t).1 ht
  apply this
  rw [hxz]
  exact htD
end GlobalTheory.CompanionTheory.Ar.LatGlue
