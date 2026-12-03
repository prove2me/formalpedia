-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.frameLieBC_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:51.430264+00:00
-- url     : https://prove2.me/submissions/e08f9140-8f2f-41b9-afcf-b71652f75e65

import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Theorems.hex_2e.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_dualMapR_comp
import Theorems.hex_e8.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isGrpPullback_factor
import Theorems.hex_17.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_baseChange
import Theorems.hex_a4.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_local
import Theorems.hex_60.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_left
import Theorems.hex_ca.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_resP
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution {S : Type} [CommRing S] (G : Over (Spec (CommRingCat.of S))) [GrpObj G] [Smooth G.hom] {d : ℕ}
    {u : Fin d → (Geo.Tor.epsR S ⟶ G)} (hu : Geo.Tor.IsLieBasis u) {k : Type} [CommRing k] [IsLocalRing k] (φ : S →+* k)
    {G' : Over (Spec (CommRingCat.of k))} [GrpObj G'] {F : G'.left ⟶ G.left}
    (h : Geo.Tor.IsGrpPullback G' G (Geo.Tor.spMap φ) F) {u' : Fin d → (Geo.Tor.epsR k ⟶ G')}
    (hu' : ∀ i, (u' i).left ≫ F = Geo.Tor.spMap (dualMapR φ) ≫ (u i).left) : Geo.Tor.IsLieBasis u' := by
  classical
  set p := (IsLocalRing.maximalIdeal k).comap φ with hp
  haveI : p.IsPrime := Ideal.comap_isPrime φ (IsLocalRing.maximalIdeal k)
  have hunit : ∀ y : p.primeCompl, IsUnit (φ y) := fun y => by
    by_contra hy
    exact y.2 ((IsLocalRing.mem_maximalIdeal _).mpr hy)
  let φp : Localization.AtPrime p →+* k := IsLocalization.lift hunit
  have hφ : φp.comp (algebraMap S (Localization.AtPrime p)) = φ := IsLocalization.lift_comp hunit
  have hsp : Geo.Tor.spMap φ = Geo.Tor.spMap φp ≫ fB S (Localization.AtPrime p) := by
    rw [← hφ, Geo.Tor.spMap_comp]
  have h2 : Geo.Tor.IsGrpPullback G' G (Geo.Tor.spMap φp ≫ fB S (Localization.AtPrime p)) F :=
    h.congr hsp rfl
  haveI hGs : ∀ s : S, Smooth (Gs G s).hom := fun s => by
    show Smooth (pullback.snd G.hom (fB S (Localization.Away s)))
    infer_instance
  haveI : Smooth ((Over.pullback (fB S (Localization.AtPrime p))).obj G).hom := by
    show Smooth (pullback.snd G.hom (fB S (Localization.AtPrime p)))
    infer_instance
  have h3 := isGrpPullback_factor (fB S (Localization.AtPrime p)) (Geo.Tor.spMap φp) h2
  refine isLieBasis_baseChange φp h3 (isLieBasis_local (p := p) hu) (fun i => ?_)
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, hu' i, Category.assoc, ← pushR_left, pushR_resP, ← hφ,
      dualMapR_comp, Geo.Tor.spMap_comp, Category.assoc]
    rfl
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, Over.w (u' i), Category.assoc,
      show (resP p (u i)).left ≫ pullback.snd G.hom (fB S (Localization.AtPrime p)) = _ from
        Over.w (resP p (u i))]
    simp
    rw [← Geo.Tor.spMap_comp, ← Geo.Tor.spMap_comp]
    congr 1
    ext x <;> simp [dualMapR, TrivSqZeroExt.algebraMap_eq_inl]
end ReciprocityTheory.ChartRestriction.G.Chart
