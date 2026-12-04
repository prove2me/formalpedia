-- Prove2me | solution 2 for GlobalTheory.NuRegular.exists_of_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:13.782978+00:00
-- url     : https://prove2.me/submissions/ec6bf352-c696-461c-b421-608d8c07264c

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntOfVgeZero
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Definitions.hex_fb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionRegularOnModelOfNuNonneg
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
open GlobalTheory GlobalTheory.NuRegular
open GlobalTheory.FieldBaseChange
variable {X Y : Scheme.{0}} {L : LB X} {L' : LB Y} {φ : Y ⟶ X}
namespace GlobalTheory.NuRegular
theorem _root_.solution {L₂ : LB X} (h : L = L₂) (w : LB.Iso L' (L.pull φ)) (k : ℕ)
    (a : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => 𝟙 Y) (fun _ => (k : ℤ))))
    (σ : LB.Sec (LB.LinComb L₂ (K := Fin 1) (fun _ => 𝟙 X) (fun _ => (k : ℤ))))
    (hσ : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J : (Z ⟶ X) → L₂.ι) (J' : (Z ⟶ Y) → L'.ι), Good L₂ z J →
      Good L' z J' → sval σ (r ≫ φ) z J =
        (gv (isoCast h φ w) r z (fun _ => J (r ≫ φ)) (J' (r ≫ 𝟙 _))).val ^ k * sval a r z J') :
    ∃ σ : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => 𝟙 X) (fun _ => (k : ℤ))),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J : (Z ⟶ X) → L.ι) (J' : (Z ⟶ Y) → L'.ι), Good L z J →
      Good L' z J' → sval σ (r ≫ φ) z J =
        (gv w r z (fun _ => J (r ≫ φ)) (J' (r ≫ 𝟙 _))).val ^ k * sval a r z J' := by
  subst h; exact ⟨σ, hσ⟩
end GlobalTheory.NuRegular
