-- Prove2me | solution 2 for GlobalTheory.WeightProbe.exists_every_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:18:31.204145+00:00
-- url     : https://prove2.me/submissions/f97b7121-d8a5-4787-a82a-16645d7c30ed

import Mathlib
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_9a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PowEqOneOfLocalLift
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_70.hex_b4.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsDimOne
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLevelOfIsAlgClosed
import Definitions.hex_58.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymLiftGlobal
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_36.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FunEqZeroOfAffine
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_InVVwIffOfNotTorsion
import Theorems.hex_d6.hex_b6.Thm_GlobalTheory_WeightProbe_pow_eq_one_of_section
import Theorems.hex_73.hex_06.Thm_GlobalTheory_WeightProbe_inVVw_iff_of_not_torsion
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_ExtendLineBundle_exists_section
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_10.hex_c6.Thm_GlobalTheory_MulLawTest_exists_dim_one
import Theorems.hex_95.hex_8a.Thm_GlobalTheory_MulLawTest_mulN
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_cf.hex_61.Thm_GlobalTheory_VVRank_vvRank
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_ee.hex_d1.Thm_GlobalTheory_nonempty_level_of_isAlgClosed
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.WeightProbe
variable {S : Scheme.{0}}
namespace GlobalTheory.WeightProbe
theorem _root_.solution : ∃ (P : PolAV (Spec (CommRingCat.of ℂ))) (T : Over (Spec (CommRingCat.of ℂ)))
    (x : T ⟶ P.A) (s : LB.Sec (LPow P.A P.L (3 ^ 2 : ℕ) T)), P.g = 1 ∧ Nonempty T.left ∧ s.f ≠ 0 ∧
      (∀ χ : Γ(T.left, ⊤)ˣ, InVVw P (3 ^ 2) 3 (fun _ : Unit => x) (fun _ => χ) s) ∧
      ∀ χ : Γ(T.left, ⊤)ˣ, ¬ InVVw' P (3 ^ 2) 3 (fun _ : Unit => x) (fun _ => χ) s := by
  obtain ⟨P, hP⟩ := MulLawTest.exists_dim_one
  have hc := (MulLawTest.mulN _ P 2 (by norm_num)).2.2.2.2 ℂ (𝟙 _) (by norm_num)
  rw [hP] at hc
  have hf : Finite {x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ P.A // x ^ 2 = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have hn : Nontrivial {x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ P.A // x ^ 2 = 1} :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [hc]; norm_num)
  obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (⟨1, one_pow 2⟩ :
    {x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ P.A // x ^ 2 = 1})
  have hx9 : x ^ (3 ^ 2) ≠ 1 := fun e => hne (Subtype.ext (by
    have : x ^ (3 ^ 2) = (x ^ 2) ^ 4 * x := by rw [← pow_mul, ← pow_succ]; rfl
    rwa [this, hx, one_pow, _root_.one_mul] at e))
  have hz := Complex.isPrimitiveRoot_exp (3 ^ 2) (by norm_num)
  have hlev := GlobalTheory.nonempty_level_of_isAlgClosed ℂ P (3 ^ 2) (hz.isUnit (by norm_num)).unit (by norm_num)
    (hz.isUnit_unit (by norm_num))
  have hu : ∀ n : ℕ, n ≠ 0 → IsUnit ((n : Γ(Spec (CommRingCat.of ℂ), ⊤))) := fun n h0 => by
    have := (IsUnit.mk0 (n : ℂ) (by exact_mod_cast h0)).map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    rwa [map_natCast] at this
  let p : (baseOver (Spec (CommRingCat.of ℂ))).left := (⊥ : PrimeSpectrum ℂ)
  obtain ⟨V, hp, -, -, hr⟩ := GlobalTheory.abelianSchemeLaws_all.1.vvRank _ P 3 _ (by decide) (hu 3 (by norm_num)) hlev
    (baseOver _) p
  have hsub : Subsingleton (baseOver (Spec (CommRingCat.of ℂ))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  obtain ⟨v, e⟩ := GlobalLift.exists_section hp
  have hy : (overResι V ≫ x) ^ (3 ^ 2) ≠ 1 := fun h => hx9 (pow_eq_one_of_section _ v e x _ h)
  have hb : VVsub P (3 ^ 2) 3 (overRes V) ≠ ⊥ := fun h => by
    have hne : Nonempty (⊤ : V.toScheme.Opens) := ⟨⟨⟨p, hp⟩, trivial⟩⟩
    have hnt : Nontrivial Γ((overRes V).left, ⊤) := Scheme.component_nontrivial V.toScheme ⊤
    rw [h, finrank_bot, hP] at hr; norm_num at hr
  have : ∃ f, (∃ h : f ∈ SecM P.A P.L (3 ^ 2 : ℕ) (overRes V), InVV P (3 ^ 2) 3 (SecM.toSec P.A ⟨f, h⟩)) ∧ f ≠ 0 := by
    by_contra H
    push Not at H
    exact hb (Submodule.span_eq_bot.2 H)
  obtain ⟨f, ⟨hf, hs⟩, h0⟩ := this
  refine ⟨P, overRes V, overResι V ≫ x, SecM.toSec P.A ⟨f, hf⟩, hP, ⟨⟨p, hp⟩⟩, h0, fun χ => ?_,
    fun χ H => hy (H.2.2.1 ())⟩
  refine (inVVw_iff_of_not_torsion P _ _ _ (fun _ => hy) _ _).2 ⟨by decide, ?_, hs⟩
  have := (hu (3 ^ 2) (by norm_num)).map (overRes V).hom.appTop.hom
  rwa [map_natCast] at this
end GlobalTheory.WeightProbe
