-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfSys.primitive_structure_sheaf_cohomology_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:20.406146+00:00
-- url     : https://prove2.me/submissions/89466c70-37b6-480d-9e04-b0fd08455666

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_e2.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechTripleRestrictCompositeInjectiveCohomologyFo
import Theorems.hex_2d.hex_b3.Thm_GlobalTheory_CompanionTheory_HopfSys_isPullO_over_comp
import Theorems.hex_91.hex_fa.Thm_GlobalTheory_CompanionTheory_HopfSys_isPullO_over_id
import Theorems.hex_47.hex_73.Thm_GlobalTheory_CompanionTheory_HopfSys_isPullO_sub
import Theorems.hex_a7.hex_b9.Thm_GlobalTheory_CompanionTheory_HopfSys_isPullO_through_unit
import Theorems.hex_7c.hex_64.Thm_GlobalTheory_CechDR_IsPullO_eq_pullHO1
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_ce.hex_a4.Thm_GlobalTheory_CechDR_isPullO_pullHO1
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge Limits
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfSys
variable {R : Type} [CommRing R]
variable (A : Over (Sp R)) [GrpObj A]
namespace GlobalTheory.CompanionTheory.HopfSys
theorem _root_.solution
    (hAx : ∀ c : HO1 (A ⊗ A).hom, IsPullO (wOver (lift (𝟙 A) (1 : A ⟶ A))) c 0 →
      IsPullO (wOver (lift (1 : A ⟶ A) (𝟙 A))) c 0 → c = 0) (c : HO1 A.hom) :
    pullHO1 (wOver μ[A]) c = pullHO1 (wOver (fst A A)) c + pullHO1 (wOver (snd A A)) c := by
  have hm := isPullO_pullHO1 (wOver μ[A]) c
  have hp := isPullO_pullHO1 (wOver (fst A A)) c
  have hq := isPullO_pullHO1 (wOver (snd A A)) c
  have one_def : (1 : A ⟶ A) = toUnit A ≫ η[A] := rfl
  have e1 : lift (𝟙 A) (1 : A ⟶ A) ≫ μ[A] = 𝟙 A := by
    rw [← Hom.mul_def, _root_.mul_one]
  have e2 : lift (1 : A ⟶ A) (𝟙 A) ≫ μ[A] = 𝟙 A := by
    rw [← Hom.mul_def, _root_.one_mul]
  have key : ∀ (f : A ⟶ A ⊗ A) {a b : HO1 A.hom}, f ≫ μ[A] = 𝟙 A →
      IsPullO (wOver (f ≫ fst A A)) c a → IsPullO (wOver (f ≫ snd A A)) c b → c - a - b = 0 →
      IsPullO (wOver f) (pullHO1 (wOver μ[A]) c - pullHO1 (wOver (fst A A)) c - pullHO1 (wOver (snd A A)) c) 0 := by
    intro f a b hμ ha hb hab
    have hcomp : ∀ (g : A ⊗ A ⟶ A) {w : HO1 A.hom}, IsPullO (wOver (f ≫ g)) c w →
        IsPullO (wOver f) (pullHO1 (wOver g) c) w := fun g w hw ↦ by
      have h1 := isPullO_pullHO1 (wOver f) (pullHO1 (wOver g) c)
      have h2 := isPullO_over_comp f g (isPullO_pullHO1 (wOver g) c) h1
      rwa [hw.eq_pullHO1.trans h2.eq_pullHO1.symm]
    have h0 : IsPullO (wOver (f ≫ μ[A])) c c := by rw [hμ]; exact isPullO_over_id _ c
    have := isPullO_sub (isPullO_sub (hcomp μ[A] h0) (hcomp (fst A A) ha)) (hcomp (snd A A) hb)
    rwa [hab] at this
  have z1 := key (lift (𝟙 A) (1 : A ⟶ A)) (a := c) (b := 0) e1
    (by rw [lift_fst]; exact isPullO_over_id _ c)
    (by rw [lift_snd, one_def]; exact isPullO_through_unit _ _ c) (by simp)
  have z2 := key (lift (1 : A ⟶ A) (𝟙 A)) (a := 0) (b := c) e2
    (by rw [lift_fst, one_def]; exact isPullO_through_unit _ _ c)
    (by rw [lift_snd]; exact isPullO_over_id _ c) (by simp)
  have z := hAx _ z1 z2
  rw [sub_sub, sub_eq_zero] at z
  exact z
end GlobalTheory.CompanionTheory.HopfSys
