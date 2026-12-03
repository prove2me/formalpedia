-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.isLieBasis_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:27:51.062137+00:00
-- url     : https://prove2.me/submissions/57b2030f-d5c7-49de-b290-799708a2991a

import Definitions.hex_da.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullbackFactor
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Theorems.hex_ca.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_resP
import Theorems.hex_67.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_prodPts_resP
import Theorems.hex_e3.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff_tanS
import Theorems.hex_94.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_prodPts_resP_inj
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_inj
import Theorems.hex_40.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_spMap
import Theorems.hex_5f.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_scale_prodPts
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_3c.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_restrict
import Theorems.hex_a5.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_prime_lift
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
namespace ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Type} [CommRing S] {G : Over (Spec (CommRingCat.of S))} [GrpObj G]
section Local
variable (p : Ideal S) [p.IsPrime]
variable [∀ s : S, Smooth (Gs G s).hom]
private theorem scaleD_comp_scaleD {R : Type} [CommRing R] (a b : R) :
    (scaleD a).comp (scaleD b) = scaleD (a * b) := by
  apply AlgHom.ext
  intro x
  ext
  · simp
  · simp only [AlgHom.comp_apply, TrivSqZeroExt.snd_map, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring
private theorem spMap_scaleD_one {R : Type} [CommRing R] {H : Over (Spec (CommRingCat.of R))}
    (w : sp (R₀ := R) (DualNumber R) ⟶ H) : spMap (scaleD (1 : R)) ≫ w = w := by
  have h1 : scaleD (1 : R) = AlgHom.id R (DualNumber R) := by
    apply AlgHom.ext
    intro x
    ext <;> simp
  have h2 : spMap (R₀ := R) (AlgHom.id R (DualNumber R)) = 𝟙 _ := by
    ext1
    simp [spMap]
  rw [h1, h2, Category.id_comp]
end Local
end ReciprocityTheory.ChartRestriction.G.Chart
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Type} [CommRing S] {G : Over (Spec (CommRingCat.of S))} [GrpObj G]
variable (p : Ideal S) [p.IsPrime]
variable [∀ s : S, Smooth (Gs G s).hom]
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution {d : ℕ} {u : Fin d → (Geo.Tor.epsR S ⟶ G)} (hu : Geo.Tor.IsLieBasis u) :
    Geo.Tor.IsLieBasis (G := Gp (G := G) p) (fun i => resP p (u i)) := by
  have hu0 := hu
  unfold Geo.Tor.IsLieBasis at hu0 ⊢
  obtain ⟨hT, hU⟩ := hu0
  have hTS : ∀ i, TanS (u i) := fun i => (isTan_iff (u i)).2 (hT i)
  refine ⟨fun i => (isTan_iff _).1 ((isTan_iff_tanS p _).2 ?_), fun w hw => ?_⟩
  · rw [pushR_resP]
    exact tanS_restrict _ (hTS i)
  · have hwS : TanS (pushR G w) := (isTan_iff_tanS p w).1 ((isTan_iff w).2 hw)
    obtain ⟨q, hq, w0, hw0, he⟩ := tan_prime_lift (p := p) hwS
    obtain ⟨c0, hc0, -⟩ := hU w0 ((isTan_iff w0).1 hw0)
    rw [isLieComb_iff] at hc0
    have hQ : IsUnit (algebraMap S (Localization.AtPrime p) q) :=
      IsLocalization.map_units (M := p.primeCompl) _ ⟨q, hq⟩
    have E : prodPts (fun i => algebraMap S (Localization.AtPrime p) (c0 i)) (fun i => resP p (u i)) =
        spMap (scaleD (algebraMap S (Localization.AtPrime p) q)) ≫ w := by
      apply pushR_inj (G := G)
      rw [pushR_prodPts_resP, ← hc0, he, pushR_spMap]
      rfl
    have hw1 : w = prodPts ((hQ.unit⁻¹ : (Localization.AtPrime p)ˣ) •
        (fun i => algebraMap S (Localization.AtPrime p) (c0 i))) (fun i => resP p (u i)) := by
      rw [Units.smul_def, ← scale_prodPts, E, ← Category.assoc, spMap_comp, scaleD_comp_scaleD,
        hQ.val_inv_mul, spMap_scaleD_one]
    refine ⟨_, (isLieComb_iff _ _ _).2 hw1, fun c' hc' => ?_⟩
    exact prodPts_resP_inj p hu (((isLieComb_iff _ _ _).1 hc').symm.trans hw1)
end ReciprocityTheory.ChartRestriction.G.Chart
