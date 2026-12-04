-- Prove2me | solution 1 for GlobalTheory.RigPullExp.cmp_whisker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:30:55.44869+00:00
-- url     : https://prove2.me/submissions/57c4c411-eb22-45bc-9d77-d57a01a65ee6

import Mathlib
import Definitions.hex_be.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinOrderIff
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_d2.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePullExpands
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalisedPullbackSectionExpandsFamily
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_38.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SectionNormMultipleAgree
import Theorems.hex_82.hex_cb.Thm_GlobalTheory_RigPullExp_cmp_fst
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_RigPullExp_snd_endK
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_fe.hex_eb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RigidNormaliserGenerators_cmp_snd
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeneratorsCompare
open GlobalTheory GlobalTheory.RigPullExp
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
  (F : Type) [Field F] [Algebra (FractionRing V) F]
namespace GlobalTheory.RigPullExp
theorem _root_.solution (φ : G ⟶ G) :
    ((TFK (R := V) F) ◁ (Over.pullback (jK V)).map φ).left ≫ RigidNormaliserGenerators.cmp G F =
      RigidNormaliserGenerators.cmp G F ≫ (TF (R := V) F ◁ φ).left := by
  refine pullback.hom_ext (f := (TF (R := V) F).hom) (g := G.hom) ?_ ?_
  · change (_ ≫ _) ≫ (fst (TF (R := V) F) G).left = (_ ≫ _) ≫ (fst (TF (R := V) F) G).left
    rw [Category.assoc, Category.assoc, cmp_fst, ← Over.comp_left, ← Over.comp_left, whiskerLeft_fst,
      whiskerLeft_fst, cmp_fst]
  · change (_ ≫ _) ≫ (snd (TF (R := V) F) G).left = (_ ≫ _) ≫ (snd (TF (R := V) F) G).left
    rw [Category.assoc, Category.assoc, RigidNormaliserGenerators.cmp_snd, ← Over.comp_left, whiskerLeft_snd, ← snd_endK,
      UnifPre.gFK, ← Category.assoc, ← Over.comp_left, whiskerLeft_snd, Over.comp_left, Category.assoc]
    rfl
end GlobalTheory.RigPullExp
