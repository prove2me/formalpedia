-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.isNormEnd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:27:48.890493+00:00
-- url     : https://prove2.me/submissions/0541bce1-18ce-4603-8f08-e1d0a1fe7b70

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_a7.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EndomorphismPullbackRigid
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_f7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTranslatedPullOfIsTransPull
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PtTie GlobalTheory.IndefiniteRowSideFullHecke.EndomorphismPullbackRigid
open GlobalTheory GlobalTheory.TransPullCompare
variable {X : Scheme.{0}} {A : Over X}
variable [GrpObj A] [IsCommMonObj A] (L : RigLB A)
variable {L}
namespace GlobalTheory.TransPullCompare
theorem _root_.solution {φ : A ⟶ A} {a b : ℤ}
    (α₀ : LB.Gen (LB.LinComb L.L (K := Fin 2) ![𝟙 A.left, φ.left] ![a, -b])) :
    IsNormEnd A L φ a b α₀ ↔ ∀ (W : Over X) (z : W.left) (J), Good L.L z J →
      val α₀ (1 : W ⟶ A).left z J = rho L W z J ^ a * rho L W z J ^ (-b) := by
  have p : ∀ (k : ℤ) {Z : Scheme.{0}} (r : Z ⟶ (𝟙_ (Over X)).left) (y : Z) (J), val (rigPow A L.L L.rig k) r y J =
    val (L := L.L) (φ := fun _ : PUnit => eSec A) (ε := fun _ => 1) L.rig r y J ^ k := fun k _ _ _ _ => map_zpow _ _ _
  constructor
  · intro H W z J hJ
    have k₀ := val_corr hJ H (toUnit W).left
    rw [val_pull hJ, val_mul hJ, p, p] at k₀
    exact k₀
  · intro H
    refine corr_of_val L.isLB fun y J hJ => ?_
    rw [val_pull hJ, val_mul hJ, p, p]
    have k₀ := H (𝟙_ (Over X)) y J hJ
    rw [rho, Hom.one_def, toUnit_unique (toUnit _) (𝟙 _)] at k₀
    exact k₀
end GlobalTheory.TransPullCompare
