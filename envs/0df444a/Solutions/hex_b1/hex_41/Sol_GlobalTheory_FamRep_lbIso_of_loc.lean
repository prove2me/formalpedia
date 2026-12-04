-- Prove2me | solution 1 for GlobalTheory.FamRep.lbIso_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:49.922157+00:00
-- url     : https://prove2.me/submissions/21014825-fef2-4c31-bc50-d5993492586f

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_0b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SurjectiveAppTopPullbackSndOfApp
import Definitions.hex_03.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppTopSurjective
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_71.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGrpPullbackOfLoc
import Theorems.hex_58.hex_92.Thm_GlobalTheory_FamRep_range_of_isPullback
import Theorems.hex_95.hex_23.Thm_GlobalTheory_BaseChangeFns_app_surjective
import Theorems.hex_fb.hex_7c.Thm_GlobalTheory_IsoDescent_lbIso_of_gens
import Theorems.hex_5d.hex_66.Thm_GlobalTheory_exists_gen_of_local_of_section
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div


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
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FamRep
namespace GlobalTheory.FamRep
theorem _root_.solution (hG : Out.GlobalFnsSt) {S : Scheme.{0}} {A : Over S} [GrpObj A] (hA : IsAbelianScheme A)
    {L M : LB A.left} (hL : L.IsLB) (hM : M.IsLB) (rL : Out.Rigidified A L) (rM : Out.Rigidified A M)
    (h : ∀ p : S, ∃ (W B : Scheme.{0}) (x : W ⟶ S) (a : B ⟶ A.left) (c : B ⟶ W),
      IsOpenImmersion x ∧ p ∈ Set.range x ∧ IsPullback a c A.hom x ∧ LBIso (L.pull a) (M.pull a)) : LBIso L M := by
  refine exists_gen_of_local_of_section A.left S A.hom (eSec A) (LB.div M L) (LB.isLB_div hM hL) (Over.w η[A])
    (BaseChangeFns.app_surjective hG S A hA S A.left (𝟙 _) (𝟙 _) A.hom (IsPullback.of_horiz_isIso ⟨by simp⟩))
    (fun p => ?_) ?_
  · obtain ⟨W, B, x, a, c, hx, hp, ha, H⟩ := h p
    have : IsOpenImmersion a := MorphismProperty.of_isPullback ha.flip hx
    refine ⟨x.opensRange, hp, ?_⟩
    have hr : Set.range (A.hom ⁻¹ᵁ x.opensRange).ι ⊆ Set.range a := by
      rintro _ ⟨y, rfl⟩
      exact (range_of_isPullback ha _).2 y.2
    have e := IsOpenImmersion.lift_fac a _ hr
    obtain ⟨w, hw⟩ := H.chartPull (chartPullSame L (fun _ : PUnit => (A.hom ⁻¹ᵁ x.opensRange).ι) _ _ _ fun _ => e.symm)
      (chartPullSame M (fun _ : PUnit => (A.hom ⁻¹ᵁ x.opensRange).ι) _ _ _ fun _ => e.symm)
    exact gen_chartPull (IsoDescent.chartPullDiv M L _) w hw
  · obtain ⟨u, hu⟩ := rL
    obtain ⟨u', hu'⟩ := rM
    obtain ⟨w, hw⟩ := IsoDescent.lbIso_of_gens hL hM _ _ _ _ u hu u' hu'
    exact gen_chartPull (IsoDescent.chartPullDiv M L _) w hw
end GlobalTheory.FamRep
