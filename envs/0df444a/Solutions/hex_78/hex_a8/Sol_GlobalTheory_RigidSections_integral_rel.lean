-- Prove2me | solution 1 for GlobalTheory.RigidSections.integral_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:50:35.066259+00:00
-- url     : https://prove2.me/submissions/bf219536-cfda-4dde-9b70-ccb6c913ee46

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtIffStalks
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Theorems.hex_10.hex_cc.Thm_P2M_GlobalTheory_RigidSections_fam_B_pr_7896a362c913
import Theorems.hex_6c.hex_b6.Thm_GlobalTheory_RigidSections_prF_fst
import Theorems.hex_05.hex_8e.Thm_GlobalTheory_RigidSections_prF_snd
import Theorems.hex_87.hex_8e.Thm_GlobalTheory_RigidSections_tf_over
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_ExpInt_secScal_sval
import Theorems.hex_09.hex_3b.Thm_GlobalTheory_PullIntegral_prB_app_injective
import Theorems.hex_c2.hex_34.Thm_GlobalTheory_PullIntegral_sec_ext_of_inj
import Theorems.hex_c2.hex_f0.Thm_GlobalTheory_SecPull_existsUnique_secPull
import Theorems.hex_e3.hex_76.Thm_P2M_GlobalTheory_FamFieldPull_fam__pr_1c2fe15d99d2
import Theorems.hex_e5.hex_da.Thm_P2M_GlobalTheory_FamPull_comp_fam_B_04005a41a3d0
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidSections
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} (hD : IsPullDeg (RingHom.id R) D D')
variable (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.RigidSections
theorem _root_.solution {k : ℕ} {s' : ∀ x : D'.X, LB.Sec (LB.LinComb D'.P.L (DegPre.famφ D' F x) (DegPre.famε k))}
    {s : ∀ x : D.X, LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F x) (DegPre.famε k))} (hs : FamRel hD F s' s)
    {r r' : R} {f : ∀ α, D.SecB k α} {f' : ∀ α, D'.SecB k α}
    (hf : ∀ α, GeneratorPullback.SecScal D.P.L (DegPre.famφ D F α) (DegPre.famε k) (s α) (D.famφB α) (DegPre.famε k) (f α)
      (DegPre.prB D F).left (scal (DegPre.BF D F).hom r))
    (hf' : ∀ α, GeneratorPullback.SecScal D'.P.L (DegPre.famφ D' F α) (DegPre.famε k) (s' α) (D'.famφB α) (DegPre.famε k) (f' α)
      (DegPre.prB D' F).left (scal (DegPre.BF D' F).hom r')) (x : D'.X) :
    IsSecPull hD.w (D'.famφB x) (D.famφB (hD.xe x)) (DegPre.famε k) (prA hD)
      (SecOps.secScale (scal D'.P.A.hom r) (f' x)) (SecOps.secScale (scal D.P.A.hom r') (f (hD.xe x))) := by
  obtain ⟨g, hg, -⟩ := SecPull.existsUnique_secPull _ _ _ _ D.P.L D'.P.L _ D.P.isLB D'.P.isLB hD.w hD.w_gen _
    (D'.famφB x) (D.famφB (hD.xe x)) (DegPre.famε k) (prA hD) (famφB_pr hD x)
    (SecOps.secScale (scal D.P.A.hom r') (f (hD.xe x)))
  have sc : ∀ {X Y Z : Scheme.{0}} {L : LB X} {φ : Fin 4 → (Y ⟶ X)} {ε : Fin 4 → ℤ} (p : Y ⟶ Spec (CommRingCat.of R))
      (c : R) (t : LB.Sec (LB.LinComb L φ ε)) (q : Z ⟶ Y) (z : Z) {J}, Good L z J →
      sval (SecOps.secScale (scal p c) t) q z J = cst (q ≫ p) z c * sval t q z J := fun p c t q z J hJ =>
    (gs_mul q z _ (hJ.mem _ q) _ _).trans (congrArg (· * _)
      ((gs_res q z le_top (hJ.mem _ q) _).trans (ExpInt.gs_scal p q z c)))
  have e : SecOps.secScale (scal D'.P.A.hom r) (f' x) = g := by
    refine SecOps.sec_ext (PullIntegral.sec_ext_of_inj D'.P.isLB (DegPre.prB D' F).left
      (PullIntegral.prB_app_injective D' F) fun y J' hJ' => ?_)
    obtain ⟨J, hJ⟩ := BoxFamily.exists_good_at (Z := (DegPre.BF D' F).left) D.P.isLB y
    have e₁ := IsSecPull.val hg (famφB_pr hD x) (𝟙 _ ≫ (DegPre.prB D' F).left) y hJ hJ'
    have e₂ := (hs x).val (famφ_pr hD F (tf_over F) (prF_fst hD F) (prF_snd hD F) x) (𝟙 _) y hJ hJ'
    have e₃ := ExpInt.secScal_sval (hf (hD.xe x)) (𝟙 _ ≫ prF hD F) y hJ
    have e₄ := ExpInt.secScal_sval (hf' x) (𝟙 _) y hJ'
    have a₁ : (𝟙 _ ≫ (DegPre.prB D' F).left) ≫ prA hD = (𝟙 _ ≫ prF hD F) ≫ (DegPre.prB D F).left := by
      rw [Category.assoc, Category.assoc, prF_snd]
    have a₂ : ∀ κ, (𝟙 _ ≫ (DegPre.prB D' F).left) ≫ D'.famφB x κ = 𝟙 _ ≫ DegPre.famφ D' F x κ := fun κ => by
      rw [Category.id_comp, Category.id_comp, FamPull.comp_famφB]
      fin_cases κ
      exacts [rfl, congrArg (fun q : DegPre.BF D' F ⟶ D'.P.A => q.left) (mul_comm (cP D' _ x) (DegPre.prB D' F)), rfl, rfl]
    have b₀ : prF hD F ≫ (DegPre.BF D F).hom = (DegPre.BF D' F).hom := Over.w (TF (R := R) F ◁ prO hD)
    have b₁ : ((𝟙 _ ≫ prF hD F) ≫ (DegPre.prB D F).left) ≫ D.P.A.hom = (DegPre.BF D' F).hom := by
      rw [Category.id_comp, Category.assoc, Over.w, b₀]
    have b₂ : (𝟙 _ ≫ prF hD F) ≫ (DegPre.BF D F).hom = (DegPre.BF D' F).hom := by rw [Category.id_comp, b₀]
    have b₃ : (𝟙 _ ≫ (DegPre.prB D' F).left) ≫ D'.P.A.hom = (DegPre.BF D' F).hom := by
      rw [Category.id_comp, Over.w]
    rw [a₁, sc _ _ _ _ _ hJ, e₃, e₂, ExpInt.gs_scal, b₁, b₂] at e₁
    simp only [a₂] at e₁
    rw [sc _ _ _ _ _ hJ', e₄, ExpInt.gs_scal, b₃, Category.id_comp (DegPre.BF D' F).hom]
    refine (Units.mul_right_inj (∏ κ, wGerm hD.w y J J' (𝟙 _ ≫ DegPre.famφ D' F x κ) ^ DegPre.famε k κ)).1
      (Eq.trans ?_ e₁)
    ring
  rw [e]
  exact hg
end GlobalTheory.RigidSections
