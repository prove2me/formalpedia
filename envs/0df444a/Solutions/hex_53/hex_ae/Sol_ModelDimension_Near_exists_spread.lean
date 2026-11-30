-- Prove2me | solution 1 for ModelDimension.Near.exists_spread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:22:46.49999+00:00
-- url     : https://prove2.me/submissions/965b9385-76ca-40e3-a59b-e970cacf9498

import Mathlib
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_61.hex_29.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_DualMapRComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
namespace ModelDimension.Near
theorem _root_.solution {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {S K : Type} [CommRing S] [Field K]
    (x : Sp S ⟶ X) (ψ : S →+* K) (f : Γ(X, U) →+* K) (hf : spMap ψ ≫ x = spMap f ≫ hU.fromSpec) :
    ∃ h : S, ψ h ≠ 0 ∧ ∃ fh : Γ(X, U) →+* Localization.Away h,
      spMap (algebraMap S (Localization.Away h)) ≫ x = spMap fh ≫ hU.fromSpec := by
  let p : PrimeSpectrum S := PrimeSpectrum.comap ψ (IsLocalRing.closedPoint K)
  let W : TopologicalSpace.Opens (PrimeSpectrum S) := x ⁻¹ᵁ U
  have hp : p ∈ (W : Set (PrimeSpectrum S)) := by
    have e : x p = hU.fromSpec (spMap f (IsLocalRing.closedPoint K)) := by
      have := congrArg (fun q : Sp K ⟶ X => q (IsLocalRing.closedPoint K)) hf
      exact this
    show x p ∈ (U : Set X)
    rw [e, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨h, rfl⟩, h1, h2⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp
    W.isOpen
  refine ⟨h, fun h0 => h1 ?_, ?_⟩
  · show ψ h ∈ (IsLocalRing.closedPoint K).asIdeal
    rw [h0]
    exact zero_mem _
  have hr : Set.range (spMap (algebraMap S (Localization.Away h)) ≫ x) ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨q, rfl⟩
    refine h2 (a := PrimeSpectrum.comap (algebraMap S (Localization.Away h)) q) fun hq => ?_
    exact q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hq (IsLocalization.Away.algebraMap_isUnit h))
  let g := IsOpenImmersion.lift hU.fromSpec _ hr
  have hg : g ≫ hU.fromSpec = _ := IsOpenImmersion.lift_fac _ _ _
  have e : spMap (Spec.preimage g).hom = g := Spec.map_preimage g
  exact ⟨(Spec.preimage g).hom, by rw [e]; exact hg.symm⟩
end ModelDimension.Near
