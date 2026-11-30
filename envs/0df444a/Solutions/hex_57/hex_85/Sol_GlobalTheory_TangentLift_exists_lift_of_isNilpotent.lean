-- Prove2me | solution 1 for GlobalTheory.TangentLift.exists_lift_of_isNilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:17.330808+00:00
-- url     : https://prove2.me/submissions/30067130-2175-4333-9f37-3d2752d456ce

import Mathlib
import Definitions.hex_16.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_PsJetEqToJetOfNonempty
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLiftOfIsNilpotent
import Theorems.hex_f8.hex_6f.Thm_GlobalTheory_exists_isAffineOpen_pair
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_exists_lift_of_smooth_of_isAffineOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TangentLift
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TangentLift
theorem _root_.solution {X S : Scheme.{0}} (f : X ⟶ S) [Smooth f] {B C : CommRingCat.{0}} (π : B ⟶ C)
    (hπ : Function.Surjective π) (hn : IsNilpotent (RingHom.ker π.hom)) (s : Spec B ⟶ S) (x₀ : Spec C ⟶ X)
    (h : x₀ ≫ f = Spec.map π ≫ s) (e : X) (he : ∀ p, x₀ p = e) :
    ∃ x : Spec B ⟶ X, Spec.map π ≫ x = x₀ ∧ x ≫ f = s := by
  obtain ⟨U, V, hU, hV, hVU, -, hxV⟩ := exists_isAffineOpen_pair f e (O := ⊤) trivial
  refine exists_lift_of_smooth_of_isAffineOpen f hU hV hVU π s x₀ h ?_ ?_ ?_
  · rintro _ ⟨p, rfl⟩
    have hp : p ∈ Set.range (PrimeSpectrum.comap π.hom) := by
      rw [range_comap_of_surjective _ _ hπ, (PrimeSpectrum.zeroLocus_eq_univ_iff _).2]
      · trivial
      · obtain ⟨n, hn⟩ := hn
        intro a ha
        exact ⟨n, by simpa [hn] using Ideal.pow_mem_pow ha n⟩
    obtain ⟨p', rfl⟩ := hp
    have e' : f (x₀ p') = s (Spec.map π p') := congr($h p')
    have : s (Spec.map π p') ∈ U := by
      rw [← e', he p']
      exact hVU hxV
    exact this
  · rintro _ ⟨p, rfl⟩
    rw [he]
    exact hxV
  · intro R A _ _ _ _ _ _ p hp φ
    have hs : Function.Surjective p := fun c => (hπ c).imp fun b hb => (hp b).trans hb
    have hk : IsNilpotent (RingHom.ker p.toRingHom) := by
      convert hn using 1
      exact Ideal.ext fun b => Eq.congr_left (hp b)
    exact ⟨Algebra.FormallySmooth.liftOfSurjective φ p hs hk,
      Algebra.FormallySmooth.comp_liftOfSurjective φ p hs hk⟩
end GlobalTheory.TangentLift
