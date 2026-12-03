-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.tan_prime_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:11:05.776649+00:00
-- url     : https://prove2.me/submissions/c6d7d3bc-1ab7-4d86-bc2f-560291446336

import Definitions.hex_df.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PairCompat
import Definitions.hex_1b.hex_1b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsAwayNotMem
import Theorems.hex_36.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ofId_ext
import Theorems.hex_22.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_away_not_mem
import Theorems.hex_36.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_cover
import Theorems.hex_d0.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_fp_chart
import Theorems.hex_a6.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_res
import Theorems.hex_6a.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_scale
import Theorems.hex_33.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_Chart_scale_scale
import Theorems.hex_a5.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_lift
import Theorems.hex_62.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_extend
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
variable {S : Type} [CommRing S] {G : Over (Spec (CommRingCat.of S))} [GrpObj G] [∀ s : S, Smooth (Gs G s).hom]
variable (p : Ideal S) [p.IsPrime]
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution {y' : sp (R₀ := S) (DualNumber (Localization.AtPrime p)) ⟶ G} (hy' : TanS y') :
    ∃ q ∈ p.primeCompl, ∃ w : sp (R₀ := S) (DualNumber S) ⟶ G, TanS w ∧
      spMap (dualMapS (Algebra.ofId S (Localization.AtPrime p))) ≫ w =
        spMap (scaleS (S := S) (algebraMap S (Localization.AtPrime p) q)) ≫ y' := by
  obtain ⟨n, s, hs, hC⟩ := exists_cover G
  have C : ∀ k, Chart (Gs G (s k)) := fun k => (hC k).some
  obtain ⟨k0, hk0⟩ := exists_away_not_mem s hs p
  have hle : Submonoid.powers (s k0) ≤ p.primeCompl := (Submonoid.powers_le (P := p.primeCompl)).mpr hk0
  let _ := awayAtPrime p (s k0) hk0
  have : IsScalarTower S (Localization.Away (s k0)) (Localization.AtPrime p) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ (Submonoid.powers (s k0)) p.primeCompl hle
  have : Algebra.FinitePresentation (Localization.Away (s k0)) Γ((Gs G (s k0)).left, (C k0).U) := fp_chart (C k0)
  let M := p.primeCompl.map (algebraMap S (Localization.Away (s k0)))
  have hM : IsLocalization (Algebra.algebraMapSubmonoid (Localization.Away (s k0)) M) (Localization.AtPrime p) := by
    have e : Algebra.algebraMapSubmonoid (Localization.Away (s k0)) M = M := by
      rw [Algebra.algebraMapSubmonoid, Algebra.algebraMap_self]
      ext x
      simp
    rw [e]
    exact IsLocalization.isLocalization_of_submonoid_le _ _ (Submonoid.powers (s k0)) p.primeCompl hle
  obtain ⟨_, ⟨q, hq, rfl⟩, y₀, hy₀, he⟩ := tanS_lift (C k0) (A := Localization.Away (s k0)) M hy'
  obtain ⟨N, w, hw, hwr⟩ := tan_extend s hs C k0 hy₀
  refine ⟨s k0 ^ N * q, p.primeCompl.mul_mem (p.primeCompl.pow_mem hk0 N) hq, w, hw, ?_⟩
  rw [show Algebra.ofId S (Localization.AtPrime p) =
      (IsScalarTower.toAlgHom S (Localization.Away (s k0)) (Localization.AtPrime p)).comp
        (Algebra.ofId S (Localization.Away (s k0))) from ofId_ext _ _, ← res_res, hwr, res_scale, he, scale_scale,
    map_pow, AlgHom.commutes, ← IsScalarTower.algebraMap_apply, map_mul, map_pow]
end ReciprocityTheory.ChartRestriction.G.Chart
