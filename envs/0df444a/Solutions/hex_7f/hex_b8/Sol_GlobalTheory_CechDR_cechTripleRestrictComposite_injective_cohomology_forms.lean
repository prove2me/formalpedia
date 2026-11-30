-- Prove2me | solution 1 for GlobalTheory.CechDR.cechTripleRestrictComposite_injective_cohomology_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:02:49.596963+00:00
-- url     : https://prove2.me/submissions/6baf56e5-da2c-40d5-a61f-77ef866d1c56

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_bd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupId
import Theorems.hex_5b.hex_9a.Thm_GlobalTheory_CechDR_cechTripleRestrictComposite_comp_pairRestrict
import Theorems.hex_26.hex_94.Thm_GlobalTheory_CatCoh_CoefMap_restrict_pull1_injective_of_sep_glue
import Theorems.hex_79.hex_d4.Thm_GlobalTheory_CatCoh_Desc_Basis_oneCocycle_vanishing_comma_of_basis
import Theorems.hex_d5.hex_e3.Thm_GlobalTheory_CatCoh_Desc_glue_comma_of_basis
import Theorems.hex_85.hex_8e.Thm_GlobalTheory_CechDR_FormExt_glue_one_forms
import Theorems.hex_4e.hex_b7.Thm_GlobalTheory_CechDR_exists_triple_below_two
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_CechDR_form_eq_zero_of_basis_cover
import Theorems.hex_4a.hex_de.Thm_GlobalTheory_CechDR_hasLoc_OAff
import Theorems.hex_ea.hex_7d.Thm_GlobalTheory_CechDR_triple_cover_affine
import Theorems.hex_ff.hex_a6.Thm_GlobalTheory_T_comma_descent_injective
import Theorems.hex_54.hex_62.Thm_GlobalTheory_restrict_glob1_bijective
import Theorems.hex_3a.hex_d9.Thm_GlobalTheory_sep_of_factoring_cover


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechDR
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {X X' X'' : Scheme.{0}}
  {s : X ⟶ Sp R} {s' : X' ⟶ Sp R'} {s'' : X'' ⟶ Sp R''} {σ : R →+* R'} {τ : R' →+* R''}
  {ψ : X'' ⟶ X'} {φ : X' ⟶ X}
variable (ψ φ)
namespace GlobalTheory.CechDR
theorem _root_.solution (s'' : X'' ⟶ Sp R'') :
    Function.Injective (cechTripleRestrictComposite ψ φ s'').pull1 ∧ Function.Injective (cechTripleRestrictComposite ψ φ s'').pull2 ∧
      Function.Injective (pullGlob1 (cechTripleRestrictComposite ψ φ s'')) := by
  have H := _root_.GlobalTheory.CechDR.hasLoc_OAff s''
  have hcov := triple_cover_affine ψ φ s''
  have hdir := exists_triple_below_two ψ φ s''
  have hs := _root_.GlobalTheory.sep_of_factoring_cover (OAff s'') _ H hcov
  have hg := _root_.GlobalTheory.CatCoh.Desc.glue_comma_of_basis (OAff s'') _ H hcov hdir
  have hv := _root_.GlobalTheory.CatCoh.Desc.Basis.oneCocycle_vanishing_comma_of_basis (OAff s'') _ H hcov hdir
  have hs1 := _root_.GlobalTheory.CechDR.form_eq_zero_of_basis_cover s'' _ hcov
  have hg1 := _root_.GlobalTheory.CechDR.FormExt.glue_one_forms s'' _ hcov hdir
  have i1 := _root_.GlobalTheory.CatCoh.CoefMap.restrict_pull1_injective_of_sep_glue _ _ hs hg
  have i2 := GlobalTheory.T.comma_descent_injective _ _ hs hg hv
  have ig := (_root_.GlobalTheory.restrict_glob1_bijective _ _ hs1 hg1).1
  have k := cechTripleRestrictComposite_comp_pairRestrict ψ φ s''
  refine ⟨fun x y e ↦ ?_, fun x y e ↦ ?_, fun x y e ↦ ?_⟩
  · obtain ⟨x0, rfl⟩ := (pairRes_bijective (ψ ≫ φ) s'').1.2 x
    obtain ⟨y0, rfl⟩ := (pairRes_bijective (ψ ≫ φ) s'').1.2 y
    rw [k.1, k.1] at e
    rw [i1 e]
  · obtain ⟨x0, rfl⟩ := (pairRes_pull2_bijective (ψ ≫ φ) s'').2 x
    obtain ⟨y0, rfl⟩ := (pairRes_pull2_bijective (ψ ≫ φ) s'').2 y
    rw [k.2.1, k.2.1] at e
    rw [i2 e]
  · obtain ⟨x0, rfl⟩ := (pairRes_bijective (ψ ≫ φ) s'').2.1.2 x
    obtain ⟨y0, rfl⟩ := (pairRes_bijective (ψ ≫ φ) s'').2.1.2 y
    rw [k.2.2, k.2.2] at e
    rw [ig e]
end GlobalTheory.CechDR
