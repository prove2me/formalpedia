-- Prove2me | solution 1 for GlobalTheory.VolBr.Model.isNef_hermitianTwistingSheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:50:24.391114+00:00
-- url     : https://prove2.me/submissions/655df127-1b65-40cc-a8d4-4530d8365e4c

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_86.hex_77.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNefHermitianTwistingSheaf
import Theorems.hex_59.hex_eb.Thm_GlobalTheory_VolBr_Model_isNef_of_small
import Theorems.hex_c7.hex_25.Thm_GlobalTheory_ProjModel_coord_mem_smallSec
import Theorems.hex_dc.hex_b5.Thm_GlobalTheory_ProjModel_nefFib_of_isAmpleLB
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_coord
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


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
namespace GlobalTheory.VolBr.Model
theorem _root_.solution (N : ℕ) : (hermitianTwistingSheaf ℤ N).IsNef N :=
  have := Geo.Tor.isProper_str ℤ N
  isNef_of_small (isArithVar_int N) _ (HermLB.semiPos_fs _ _ _ _ _ _)
    (ProjModel.nefFib_of_isAmpleLB (hermitianTwistingSheaf ℤ N) (isAmple_projective_O_one ℤ N)) fun x =>
    have ⟨a, ha⟩ := Opens.mem_iSup.1 ((iSup_nonzeroLocus_coord ℤ N).ge (Opens.mem_top x))
    ⟨_, ProjModel.coord_mem_smallSec ℤ N a, ha⟩
end GlobalTheory.VolBr.Model
