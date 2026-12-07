-- Prove2me | solution 1 for GlobalTheory.VolBr.Model.Bl_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:59:50.680778+00:00
-- url     : https://prove2.me/submissions/d896121d-1eb4-428f-894a-b2129ad66515

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_86.hex_77.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNefHermitianTwistingSheaf
import Theorems.hex_84.hex_6a.Thm_GlobalTheory_VolBr_Model_exists_int_of_regAt
import Theorems.hex_47.hex_33.Thm_GlobalTheory_VolBr_Model_nu_int
import Theorems.hex_fe.hex_34.Thm_GlobalTheory_VolBr_IntExample_loc_eq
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
open IntExample
namespace GlobalTheory.VolBr.Model
theorem _root_.solution (a : ℤ) : pair.Bl a 1 1 = (fun n : ℤ => (n : (Sp ℤ).functionField)) '' Set.Icc (-3) 3 := by
  have e (n : ℤ) (σ) (y : CxPts (𝟙 (Sp ℤ)) σ) : pair.nu a 1 σ y n ≤ 1 ↔ n ∈ Set.Icc (-3 : ℤ) 3 := by
    rw [nu_int, Int.cast_one, one_mul, Real.exp_neg, Real.exp_log (by norm_num), ← div_eq_mul_inv,
      div_le_one (by norm_num), Set.mem_Icc, ← abs_le]
    exact_mod_cast Iff.rfl
  ext f
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := exists_int_of_regAt (f := f) fun x => by
      have := h.1 x PUnit.unit PUnit.unit trivial trivial
      erw [loc_eq] at this
      exact this
    exact ⟨n, (e n _ intPt).1 (h.2 _ _), rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨fun x i j _ _ => by rw [loc_eq]; exact ⟨n, map_intCast _ n⟩, fun σ y => (e n σ y).2 hn⟩
end GlobalTheory.VolBr.Model
