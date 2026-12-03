-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.frameLieBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:50.298009+00:00
-- url     : https://prove2.me/submissions/f28a1177-0bc6-420b-9414-7b1ddba457c9

import Definitions.hex_da.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullbackFactor
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Theorems.hex_a4.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_local
import Theorems.hex_4a.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_Chart_dualMapS_fst
import Theorems.hex_a3.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_Chart_dualMapS_snd
import Theorems.hex_e8.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isGrpPullback_factor
import Theorems.hex_17.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Type} [CommRing S] {G : Over (Spec (CommRingCat.of S))} [GrpObj G]
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution {S : Type} [CommRing S] (G : Over (Spec (CommRingCat.of S))) [GrpObj G] [Smooth G.hom] {d : ℕ}
    {u : Fin d → (Geo.Tor.epsR S ⟶ G)} (hu : Geo.Tor.IsLieBasis u) {k : Type} [Field k] (φ : S →+* k)
    {G' : Over (Spec (CommRingCat.of k))} [GrpObj G'] {F : G'.left ⟶ G.left}
    (h : Geo.Tor.IsGrpPullback G' G (Geo.Tor.spMap φ) F) {u' : Fin d → (Geo.Tor.epsR k ⟶ G')}
    (hu' : ∀ i, (u' i).left ≫ F = Geo.Tor.spMap (dualMapR φ) ≫ (u i).left) : Geo.Tor.IsLieBasis u' := by
  classical
  haveI : ∀ s : S, Smooth (Gs G s).hom := fun s => by
    show Smooth (pullback.snd G.hom (fB S (Localization.Away s)))
    first
    | infer_instance
    | exact MorphismProperty.pullback_snd (P := @Smooth) _ _ (inferInstance : Smooth G.hom)
  haveI hpr : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let φp : Localization.AtPrime (RingHom.ker φ) →+* k :=
    IsLocalization.lift (M := (RingHom.ker φ).primeCompl) (S := Localization.AtPrime (RingHom.ker φ)) (g := φ)
      (fun s => isUnit_iff_ne_zero.2 fun h0 => s.2 (RingHom.mem_ker.2 h0))
  have hφ : φp.comp (algebraMap S (Localization.AtPrime (RingHom.ker φ))) = φ := IsLocalization.lift_comp _
  haveI : Smooth (Gp (G := G) (RingHom.ker φ)).hom := by
    show Smooth (pullback.snd G.hom (fB S (Localization.AtPrime (RingHom.ker φ))))
    first
    | infer_instance
    | exact MorphismProperty.pullback_snd (P := @Smooth) _ _ (inferInstance : Smooth G.hom)
  have hsp : Geo.Tor.spMap φ = Geo.Tor.spMap φp ≫ fB S (Localization.AtPrime (RingHom.ker φ)) := by
    simp only [Geo.Tor.spMap, fB]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
  have h2 : Geo.Tor.IsGrpPullback G' G (Geo.Tor.spMap φp ≫ fB S (Localization.AtPrime (RingHom.ker φ))) F :=
    h.congr hsp rfl
  have h3 := isGrpPullback_factor (fB S (Localization.AtPrime (RingHom.ker φ))) (Geo.Tor.spMap φp) h2
  refine isLieBasis_baseChange (G := Gp (G := G) (RingHom.ker φ)) φp h3
    (isLieBasis_local (RingHom.ker φ) hu) (fun j => ?_)
  have hring : (dualMapR φp).comp (dualMapS (Algebra.ofId S (Localization.AtPrime (RingHom.ker φ)))).toRingHom =
      dualMapR φ := by
    conv_rhs => rw [← hφ]
    apply RingHom.ext
    intro x
    apply TrivSqZeroExt.ext <;> simp [dualMapR, dualMapS_fst, dualMapS_snd]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, hu' j]
    simp only [resP, pullR, Over.homMk_left, Category.assoc, IsPullback.lift_fst, Over.comp_left, spMap]
    rw [← Category.assoc, Geo.Tor.spMap, Geo.Tor.spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hring]
  · rw [Category.assoc, pullback.lift_snd]
    simp only [resP, pullR, Over.homMk_left, Category.assoc, IsPullback.lift_snd]
    rw [← Category.assoc, Over.w (u' j)]
    simp only [Geo.Tor.epsR, sp, Over.mk_hom, Geo.Tor.spMap]
    erw [IsPullback.lift_snd]
    simp only [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    simp [dualMapR, TrivSqZeroExt.algebraMap_eq_inl]
end ReciprocityTheory.ChartRestriction.G.Chart
