-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.eq_comp_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:34:35.731393+00:00
-- url     : https://prove2.me/submissions/4f65420c-e061-4669-a118-280e0f50faf2

import Mathlib
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_54.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_SpecMapAwayFnEquivAwayChart
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
import Theorems.hex_04.hex_a4.Thm_GlobalTheory_LB_evalPt_eq_zero_iff
import Theorems.hex_39.hex_1b.Thm_GlobalTheory_WeierstrassCurve_originValue_originParam
import Theorems.hex_65.hex_33.Thm_GlobalTheory_WeierstrassCurve_eq_spMap_zero_of_evalPt
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus RelAmple powOver)
open GlobalTheory.TangentOrigin GlobalTheory.LBGerm
open GlobalTheory
open GlobalTheory.WeierstrassCurve
open LB
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)
namespace GlobalTheory.WeierstrassCurve
theorem _root_.solution {T : Scheme.{0}} (g : T ⟶ scheme W) : g = g ≫ toSpec W ≫ zero W ↔
    ⊤ ≤ g ⁻¹ᵁ originOpen W ∧ (g.app (originOpen W)).hom (originParam W) = 0 := by
  constructor
  · intro e
    have key : ∀ q : T ⟶ Sp R, ⊤ ≤ (q ≫ zero W) ⁻¹ᵁ originOpen W ∧
        ((q ≫ zero W).app (originOpen W)).hom (originParam W) = 0 := fun q => by
      refine ⟨fun t _ => (zero_preimage_originOpen W).ge (Set.mem_univ (q t)), ?_⟩
      have := (evalPt_eq_zero_iff _ _ _).1 (originValue_originParam W)
      exact (congrArg (q.app _).hom this).trans (map_zero _)
    rw [e, ← Category.assoc]
    exact key _
  · rintro ⟨h, hz⟩
    refine T.affineCover.hom_ext _ _ fun i => ?_
    obtain ⟨ρ, hρ⟩ := Spec.map_surjective (T.affineCover.f i ≫ g ≫ toSpec W)
    have h' : ⊤ ≤ (T.affineCover.f i ≫ g) ⁻¹ᵁ originOpen W :=
      fun t _ => h (Set.mem_univ (T.affineCover.f i t))
    have := eq_spMap_zero_of_evalPt (x := T.affineCover.f i ≫ g) (ρ := ρ.hom)
      ((Category.assoc _ _ _).trans hρ.symm) h' ((evalPt_eq_zero_iff _ _ _).2
        ((congrArg ((T.affineCover.f i).app _).hom hz).trans (map_zero _)))
    exact this.trans ((congrArg (· ≫ zero W) hρ).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
end GlobalTheory.WeierstrassCurve
