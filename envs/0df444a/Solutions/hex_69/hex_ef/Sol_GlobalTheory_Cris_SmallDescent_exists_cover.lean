-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:23.933996+00:00
-- url     : https://prove2.me/submissions/0da12c23-4567-40ad-8400-e71e38bf416a

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
namespace GlobalTheory.Cris.SmallDescent
theorem _root_.solution {K : Type} {U : K → X.Opens} (hU : ⨆ i, U i = ⊤) (T : Thick κ s) :
    ∃ (σ : Finset T.B), Ideal.span (σ : Set T.B) = ⊤ ∧
      ∀ x ∈ σ, ∀ (S : Thick κ s) (a : T ⟶ S), IsUnit (a.φ x) → IsSmall κ s U S := by
  let G : Set T.B := {x | ∀ (S : Thick κ s) (a : T ⟶ S), IsUnit (a.φ x) → IsSmall κ s U S}
  suffices h : Ideal.span G = ⊤ by
    obtain ⟨σ, h1, h2⟩ := (Ideal.span_eq_top_iff_finite G).1 h
    exact ⟨σ, h2, fun x hx ↦ h1 hx⟩
  have h0 : (Ideal.span G).map T.π = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let p : PrimeSpectrum T.B₀ := ⟨m, hm.isPrime⟩
    have hp : T.x p ∈ ⨆ i, U i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hp
    obtain ⟨_, ⟨y, rfl⟩, hy, hyU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (a := p) (u := (T.x ⁻¹ᵁ U i).1) hi (T.x ⁻¹ᵁ U i).isOpen
    obtain ⟨y, rfl⟩ := T.surj y
    refine hy (hle (Ideal.mem_map_of_mem _ (Ideal.subset_span fun S a ha ↦ ⟨i, fun q _ ↦ ?_⟩)))
    rw [← a.pt]
    refine hyU (a := spMap a.φ₀ q) fun hq ↦ ?_
    have hq' : a.φ₀ (T.π y) ∈ PrimeSpectrum.asIdeal q := hq
    rw [a.comm] at hq'
    exact (PrimeSpectrum.isPrime q).ne_top (Ideal.eq_top_of_isUnit_mem _ hq' (ha.map S.π))
  obtain ⟨z, hz, hz1⟩ := (Ideal.mem_map_iff_of_surjective T.π T.surj).1
    (h0 ▸ Submodule.mem_top : (1 : T.B₀) ∈ (Ideal.span G).map T.π)
  have hJ : z - 1 ∈ T.J := (T.ker _).1 (by rw [map_sub, hz1, map_one, sub_self])
  have hnil : IsNilpotent (z - 1) := by
    obtain ⟨N, hN⟩ := T.nil
    refine ⟨N, ?_⟩
    have := hN (List.replicate N (1, z - 1)) (fun p hp ↦ by rw [List.eq_of_mem_replicate hp]; exact hJ)
      (by simp)
    simpa [T.δ.dpow_one hJ] using this
  refine Ideal.eq_top_of_isUnit_mem _ hz ?_
  simpa using hnil.isUnit_add_one
end GlobalTheory.Cris.SmallDescent
