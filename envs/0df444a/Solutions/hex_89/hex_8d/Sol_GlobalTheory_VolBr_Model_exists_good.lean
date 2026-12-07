-- Prove2me | solution 1 for GlobalTheory.VolBr.Model.exists_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:04:53.445942+00:00
-- url     : https://prove2.me/submissions/a9e1ca9e-7e9e-407d-a74f-38d5a475d4d8

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_86.hex_77.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNefHermitianTwistingSheaf
import Theorems.hex_29.hex_26.Thm_GlobalTheory_VolBr_Model_good_dbl
import Theorems.hex_d5.hex_96.Thm_GlobalTheory_VolBr_Model_not_good_dbl
import Theorems.hex_b9.hex_d8.Thm_GlobalTheory_VolBr_Model_isNef_hermitianTwistingSheaf
import Theorems.hex_ec.hex_39.Thm_GlobalTheory_VolBr_Model_gen_mem_coord
import Theorems.hex_6c.hex_6e.Thm_GlobalTheory_VolBr_Model_coord_ne_top
import Theorems.hex_e5.hex_1d.Thm_GlobalTheory_AmpleModel_coord_ne_top
import Theorems.hex_c7.hex_25.Thm_GlobalTheory_ProjModel_coord_mem_smallSec
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_coord
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.VolBr GlobalTheory.VolBr.Model
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
attribute [local instance] GlobalTheory.VolBr.Model.isIntegral_line
namespace GlobalTheory.VolBr.Model
theorem _root_.solution : IsArithVar (PSpace.str ℤ 1) 1 ∧ ∃ (P : Pair (PSpace.str ℤ 1)) (t : (PSpace ℤ 1).functionField),
    P.L = hermitianTwistingSheaf ℤ 1 ∧ P.A = hermitianTwistingSheaf ℤ 1 ∧ P.Good 1 2 1 t ∧ ¬ P.Good 1 2 1 1 := by
  obtain ⟨t, -, ht⟩ := good_dbl (A := hermitianTwistingSheaf ℤ 1) (u := coord ℤ 1 1) (hu := gen_mem_coord 1) (isAmple_projective_O_one ℤ 1)
    (isNef_hermitianTwistingSheaf 1) (ProjModel.coord_mem_smallSec ℤ 1 1) (ProjModel.coord_mem_smallSec ℤ 1 0) (gen_mem_coord 0)
    fun x => by
      obtain ⟨a, ha⟩ := Opens.mem_iSup.1 ((iSup_nonzeroLocus_coord ℤ 1).ge (Opens.mem_top x))
      fin_cases a
      · exact .inr ha
      · exact .inl ha
  exact ⟨isArithVar_int 1, _, t, rfl, rfl, ht, not_good_dbl coord_ne_top⟩
end GlobalTheory.VolBr.Model
