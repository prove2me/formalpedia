-- Prove2me | solution 1 for GlobalTheory.SmoothNearFibre.exists_smoothOfRelativeDimension_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T15:38:35.662929+00:00
-- url     : https://prove2.me/submissions/aef9c1af-65b4-4a6c-8cb2-0094e9d79e83

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_59.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionAndGeometricallyConnect
import Definitions.hex_ab.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmoothOfRelDimOfIsUnitProperFlat
import Theorems.hex_ab.hex_92.Thm_GlobalTheory_SmoothNearFibre_exists_opens_of_flat
import Theorems.hex_1c.hex_ef.Thm_GlobalTheory_SmoothNearFibre_smoothOfRelativeDimension_pullback_snd
import Theorems.hex_95.hex_50.Thm_GlobalTheory_VeryDenseFibres_spMap_apply_asIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.SmoothNearFibre
open GlobalTheory.VeryDenseFibres
namespace GlobalTheory.SmoothNearFibre
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (Z : Scheme.{0}) (s : Z ⟶ Sp R) (g : ℕ) (K : Type) [Field K] (x : R →+* K), IsProper s → Flat s → SmoothOfRelativeDimension g (pullback.snd s (spMap x)) → ∃ f : R, x f ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (φ : R →+* R'), IsUnit (φ f) → SmoothOfRelativeDimension g (pullback.snd s (spMap φ)) := by
  intro R _ _ Z s g K _ x hprop hflat hsm
  have : LocallyOfFinitePresentation s := inferInstance
  let U : Z.Opens := sSup {W : Z.Opens | SmoothOfRelativeDimension g (W.ι ≫ s)}
  have hpt : ∀ w : Sp K, ∀ z : Z, (s z).asIdeal = RingHom.ker x → z ∈ U := by
    intro w z hz
    have hzw : s z = spMap x w := PrimeSpectrum.ext (by rw [hz, spMap_apply_asIdeal])
    obtain ⟨W, hzW, hW⟩ :=
      exists_opens_of_flat (R := CommRingCat.of R) s (spMap x) g hsm z w hzw
    exact TopologicalSpace.Opens.mem_sSup.mpr ⟨W, hW, hzW⟩
  let w₀ : Sp K := IsLocalRing.closedPoint K
  let C : Set (Sp R) := s '' (U : Set Z)ᶜ
  have hC : IsClosed C := s.isClosedMap _ U.isOpen.isClosed_compl
  have hp : spMap x w₀ ∈ Cᶜ := by
    rintro ⟨z, hzU, hzp⟩
    apply hzU
    apply hpt w₀ z
    rw [hzp, spMap_apply_asIdeal]
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfC⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hC.isOpen_compl
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    apply hpf
    show f ∈ (spMap x w₀).asIdeal
    rw [spMap_apply_asIdeal]
    exact hf0
  · intro R' _ φ hφ
    apply smoothOfRelativeDimension_pullback_snd
    intro z w hzw
    have hzU : z ∈ U := by
      by_contra hzU
      have hmem : s z ∈ C := ⟨z, hzU, rfl⟩
      apply hfC (PrimeSpectrum.mem_basicOpen _ _ |>.mpr ?_) hmem
      rw [hzw]
      show f ∉ (PrimeSpectrum.comap (CommRingCat.ofHom φ).hom w).asIdeal
      intro hfw
      exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hfw hφ)
    obtain ⟨W, hW, hzW⟩ := TopologicalSpace.Opens.mem_sSup.mp hzU
    exact ⟨W, hzW, hW⟩
end GlobalTheory.SmoothNearFibre
