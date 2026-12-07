-- Prove2me | solution 1 for GlobalTheory.VolBr.Model.coord_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:47:05.216184+00:00
-- url     : https://prove2.me/submissions/e9812b72-c81f-49fb-b6b0-52c210322f33

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_86.hex_77.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNefHermitianTwistingSheaf
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.VolBr GlobalTheory.VolBr.Model
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
attribute [local instance] GlobalTheory.VolBr.Model.isIntegral_line
namespace GlobalTheory.VolBr.Model
theorem _root_.solution : nonzeroLocus (coord ℤ 1 1) ≠ ⊤ := by
  intro h
  rw [nonzeroLocus_coord] at h
  have h1 : (PSpace ℤ 1).basicOpen (ratio ℤ 1 0 1) = chart ℤ 1 0 :=
    basicOpen_ratioOn.trans ((congrArg (_ ⊓ ·) h).trans (inf_top_eq _))
  have h2 : IsUnit (ratio ℤ 1 0 1) := (PSpace ℤ 1).toRingedSpace.isUnit_of_isUnit_germ _ _ fun x hx =>
    ((PSpace ℤ 1).mem_basicOpen _ x hx).1 (h1.ge hx)
  rw [← chartAlgEquiv_X ℤ 1 0 ⟨1, by decide⟩] at h2
  have h3 := (h2.map (chartAlgEquiv ℤ 1 0).symm).map MvPolynomial.constantCoeff
  rw [AlgEquiv.symm_apply_apply, MvPolynomial.constantCoeff_X] at h3
  exact not_isUnit_zero h3
end GlobalTheory.VolBr.Model
