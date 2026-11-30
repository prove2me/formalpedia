-- Prove2me | solution 1 for GlobalTheory.CoordFn.exists_coordFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:51:59.323109+00:00
-- url     : https://prove2.me/submissions/c8a7c2de-07cb-460e-8d6a-5e11c0e010a9

import Mathlib
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_76.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddXYZOrChordXYZOrOriginXYZNeZero
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsIsoAppLEOfOpensRange
import Theorems.hex_7a.hex_15.Thm_GlobalTheory_CoordFn_isIso_appLE_of_opensRange
import Theorems.hex_0e.hex_a1.Thm_GlobalTheory_CoordFn_appLE_SpecMap_comp
import Theorems.hex_80.hex_75.Thm_GlobalTheory_CoordFn_appLE_structure
import Theorems.hex_8c.hex_ee.Thm_GlobalTheory_CoordFn_top_le_preimage
import Theorems.hex_cb.hex_9a.Thm_P2M_GlobalTheory_CoordFn_surjective_eval_Hom_awayCoord_b9296fda01ae
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
open GlobalTheory GlobalTheory.CoordFn
namespace GlobalTheory.CoordFn
theorem _root_.solution : ∀ (R : Type) [CommRing R] (W : WeierstrassCurve R), ∃ c : ∀ i j : Fin 3, Γ(scheme W, coordOpen W i), (∀ (i j : Fin 3) (A : Type) [CommRing A] (ρ : R →+* A) (P : Fin 3 → A) (hP : IsUnimodularSol (W.map ρ) P) (h : ⊤ ≤ ptHom W ρ P hP ⁻¹ᵁ coordOpen W i), (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom (((ptHom W ρ P hP).appLE (coordOpen W i) ⊤ h).hom (c i j)) * P i = P j) ∧ ∀ i, Function.Surjective (MvPolynomial.eval₂Hom (((toSpec W).appLE ⊤ (coordOpen W i) le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) (c i)) := by
  intro R _ W
  let φ : ∀ i : Fin 3, Γ(scheme W, coordOpen W i) ⟶ CommRingCat.of (AwayRing W i) := fun i =>
    (awayChart W i).appLE (coordOpen W i) ⊤ (top_le_preimage W i) ≫ (Scheme.ΓSpecIso _).hom
  have hφ : ∀ i, Function.Bijective (φ i).hom := fun i => by
    have := isIso_appLE_of_opensRange (awayChart W i) _ (opensRange_awayChart W i)
      (top_le_preimage W i)
    have : IsIso (φ i) := by dsimp only [φ]; infer_instance
    exact ConcreteCategory.bijective_of_isIso (φ i)
  choose c hc using fun i j => (hφ i).2 (awayCoord W i j)
  refine ⟨c, ?_, ?_⟩
  · intro i j A _ ρ P hP h
    have hi : IsUnit (P i) := by
      rw [ptHom_preimage_coordOpen] at h
      have h1 : PrimeSpectrum.basicOpen (P i) = ⊤ := top_le_iff.mp h
      by_contra hn
      obtain ⟨m, hm, hx⟩ := exists_max_ideal_of_mem_nonunits hn
      have : (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen (P i) := by
        rw [h1]; trivial
      exact this hx
    have e := appLE_SpecMap_comp (awayChart W i)
      (CommRingCat.ofHom (awayEval W i ρ P hP.equation hi)) (coordOpen W i)
      (top_le_preimage W i) _ (ptHom_eq_awayChart W i ρ P hP hi) h
    have e2 := congrArg (fun k => k.hom (c i j)) e
    have e3 : (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
        (((ptHom W ρ P hP).appLE (coordOpen W i) ⊤ h).hom (c i j)) =
        awayEval W i ρ P hP.equation hi ((φ i).hom (c i j)) := e2
    rw [e3, hc, awayEval_awayCoord_mul]
  · intro i
    have e := appLE_structure (awayChart W i) (CommRingCat.ofHom (awayConst W i)) (coordOpen W i)
      (top_le_preimage W i) (toSpec W) (awayChart_toSpec W i)
    have key : (φ i).hom.comp (MvPolynomial.eval₂Hom
        (((toSpec W).appLE ⊤ (coordOpen W i) le_top).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) (c i)) =
        MvPolynomial.eval₂Hom (awayConst W i) (awayCoord W i) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        exact congrArg (fun k => k.hom r) e
      · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', hc]
    intro y
    obtain ⟨p, hp⟩ := surjective_eval₂Hom_awayCoord W i ((φ i).hom y)
    exact ⟨p, (hφ i).1 ((RingHom.congr_fun key p).trans hp)⟩
end GlobalTheory.CoordFn
