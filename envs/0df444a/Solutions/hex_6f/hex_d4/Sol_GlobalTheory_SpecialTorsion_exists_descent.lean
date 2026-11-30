-- Prove2me | solution 1 for GlobalTheory.SpecialTorsion.exists_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:22.081124+00:00
-- url     : https://prove2.me/submissions/43c552b9-e8ae-48f9-af05-757b29ec5633

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClassicalLiftOfSmooth
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_dd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_AdelicGL2ExtOfLocalComponents
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpecialFibreTorsionEqReductions
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_07.hex_02.Thm_GlobalTheory_SpecialTorsion_exists_affine_fac
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.SpecialTorsion
variable {S S' : Scheme.{0}}
namespace GlobalTheory.SpecialTorsion
theorem _root_.solution {V K O C : Type} [CommRing V] [Field K] [CommRing O] [IsLocalRing O] [Field C]
    (a : V →+* K) (ha : Function.Injective a) (b : K →+* C) (d : O →+* C)
    (hV : ∀ x : K, b x ∈ Set.range d → x ∈ Set.range a) {X : Scheme.{0}} (c : Sp O ⟶ X) (x : Sp K ⟶ X)
    (h : spMap d ≫ c = spMap b ≫ x) : ∃ y : Sp V ⟶ X, spMap a ≫ y = x := by
  obtain ⟨R, i, hi, g, rfl⟩ := exists_affine_fac c
  have hr : Set.range x ⊆ Set.range i := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z⟩ : Nonempty (Sp C) := inferInstance
    have hy : y = spMap b z := Subsingleton.elim (α := PrimeSpectrum K) _ _
    refine ⟨(spMap d ≫ Spec.map g) z, ?_⟩
    rw [hy, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, h]
  obtain ⟨g', hg'⟩ := Spec.map_surjective (IsOpenImmersion.lift i x hr)
  have hx : Spec.map g' ≫ i = x := by rw [hg', IsOpenImmersion.lift_fac]
  subst hx
  rw [← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp] at h
  have h' := Spec.map_injective h
  have hm : ∀ r, g'.hom r ∈ a.range := fun r => hV _ ⟨g.hom r, congrArg (fun f => f.hom r) h'⟩
  let e : V ≃+* a.range := RingEquiv.ofBijective a.rangeRestrict
    ⟨fun _ _ h => ha (congrArg Subtype.val h), a.rangeRestrict_surjective⟩
  refine ⟨Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp (g'.hom.codRestrict _ hm))) ≫ i, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext r
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_, hm r⟩)
end GlobalTheory.SpecialTorsion
