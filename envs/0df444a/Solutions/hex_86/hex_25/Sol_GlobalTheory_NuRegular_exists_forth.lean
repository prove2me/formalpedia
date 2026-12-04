-- Prove2me | solution 1 for GlobalTheory.NuRegular.exists_forth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:03.781456+00:00
-- url     : https://prove2.me/submissions/ebbbe8ce-93b4-4df4-852c-3cbc59dc3925

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntOfVgeZero
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Definitions.hex_fb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionRegularOnModelOfNuNonneg
import Theorems.hex_ce.hex_35.Thm_GlobalTheory_NuRegular_gw_isoSrc
import Theorems.hex_f1.hex_6a.Thm_GlobalTheory_NuRegular_isoSrc_isGen
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) {w : LB.Iso L' (L.pull φ)} (hw : w.IsGen) (k : ℕ) {P : Scheme.{0}}
    {p : P ⟶ X} (n : P ⟶ Y) (e : p = n ≫ φ)
    (a : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => 𝟙 Y) (fun _ => (k : ℤ)))) :
    ∃ b : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => p) (fun _ => (k : ℤ))),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ P) (z : Z) i i', φ ((r ≫ n) z) ∈ L.U i → (r ≫ n) z ∈ L'.U i' →
        powVal b r z i = (gv w (r ≫ n) z (fun _ => i) i').val ^ k * powVal a (r ≫ n) z i' := by
  obtain ⟨b, hb⟩ := exists_move hL' hL (isoSrc_isGen hw) n k n rfl e a
  refine ⟨b, fun Z r z i i' hi hi' => (hb Z r z i i' hi hi').trans (congrArg (· * _) ?_)⟩
  rw [zpow_natCast, Units.val_pow_eq_pow_val]
  exact congrArg (fun u : (Z.presheaf.stalk z)ˣ => u.val ^ k)
    (gw_isoSrc w (r ≫ n) z i (fun _ => i') hi (mem_pull.2 hi'))
end GlobalTheory.NuRegular
