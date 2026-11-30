-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.TG.nonzero_of_isTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:59:16.829847+00:00
-- url     : https://prove2.me/submissions/92d9605f-19e9-42f3-b874-e304a7d6ce62

import Definitions.hex_85.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenFam
import Definitions.hex_e1.hex_f9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenIff
import Theorems.hex_a5.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_app_injective_of_flat_surj
import Theorems.hex_5c.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_flat_B
import Theorems.hex_c2.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_resTop_scal
import Theorems.hex_19.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_sec_div
import Theorems.hex_fc.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_toW_mul_eq_zero
import Theorems.hex_82.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_weightIndep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.overlappingInstances false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TG
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing QForm SectionScalarValuation
open IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R}
  {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace ReciprocityTheory.ChartRestriction.G.DVR.TG
theorem _root_.solution [IsDiscreteValuationRing R] (hI : I = maximalIdeal R) (U : Unif I D A G)
    {ϑ : H0 U.LG.L 1} (hϑ : IsTheta U ϑ) : NonzeroOnSpecial U ϑ := by
  subst hI
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := flat_B (D := D)
  obtain ⟨f, hexp, hgen⟩ := hϑ 0
  by_contra hnz
  have hvan : ∀ j, ((fstG (maximalIdeal R) 0 G).left.app _).hom (ϑ.f j) = 0 := fun j => by
    by_contra h
    exact hnz ⟨j, h⟩
  have hpG := ReciprocityTheory.ChartRestriction.G.Out.WeightPf.weightIndep R (maximalIdeal R) D A G U.toUnifPre 0 1 ϑ f hvan hexp
  have hB : ∀ j, (pullback.fst D.toPre.P.A.hom (thick R (maximalIdeal R) 0)).app _ ((f 0).f j) = 0 := by
    intro j
    have := (U.gt 0).q_flat
    have := (U.gt 0).q_surj
    apply app_injective_of_flat_surj (U.gt 0).q.left
    rw [map_zero]
    have h := hpG 0 j
    have e : (U.gt 0).pG.left = (U.gt 0).q.left ≫ pullback.fst D.toPre.P.A.hom (thick R (maximalIdeal R) 0) := rfl
    rw [e, Scheme.Hom.comp_app] at h
    exact h
  obtain ⟨g0, hg0⟩ := sec_div D.toPre.P.A.hom (f 0) hϖ.ne_zero (J := maximalIdeal R ^ (0 + 1))
    (by rw [zero_add, pow_one, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]) hB
  obtain ⟨a, ha, -⟩ := hgen g0
  have hf0 : ∀ j, (f 0).f j = 0 := by
    intro j
    have h1 : toW D.toPre.P.A.hom _ (1 - ϖ * a) * (f 0).f j = 0 := by
      rw [map_sub, map_one, map_mul, sub_mul, _root_.one_mul, _root_.mul_assoc]
      have := ha j
      rw [resTop_scal] at this
      rw [← this, ← hg0 j, sub_self]
    refine toW_mul_eq_zero D.toPre.P.A.hom _ ?_ h1
    intro h
    apply hϖ.not_isUnit
    have h' : ϖ * a = 1 := by linear_combination -h
    exact ⟨⟨ϖ, a, h', by rw [mul_comm]; exact h'⟩, rfl⟩
  obtain ⟨b, -, hb⟩ := hgen (f 0)
  have e1 := hb 1 fun j => by rw [hf0 j, mul_zero]
  have e0 := hb 0 fun j => by rw [hf0 j, mul_zero]
  exact one_ne_zero (e1.trans e0.symm)
end ReciprocityTheory.ChartRestriction.G.DVR.TG
