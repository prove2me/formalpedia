-- Prove2me | solution 1 for GlobalTheory.LineHomSec.eq_zero_of_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:47.565618+00:00
-- url     : https://prove2.me/submissions/2a17bf5f-87cd-4656-bf58-dc7d6ec73bff

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ec.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecDetDualTensorSupport
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineHomSec
variable {X : Scheme.{0}} {F Q : X.Modules} {U V W : X.Opens}
variable (s : F ⟶ Q)
namespace GlobalTheory.LineHomSec
theorem _root_.solution (hF : IsVB F 1) (hQ : IsVB Q 1)
    (H : ∀ (c' : Chart F 1) (c : Chart Q 1) (z : X), z ∈ c'.U ⊓ c.U → coef s c' c = 0) : s = 0 := by
  ext V x
  choose U' e' hU' he' using hF
  choose U e hU he using hQ
  refine TopCat.Sheaf.eq_of_locally_eq' (C := Ab) ⟨Q.presheaf, Q.isSheaf⟩
    (fun z : V => V ⊓ (U' z ⊓ U z)) V (fun z => homOfLE inf_le_left)
    (fun z hz => Opens.mem_iSup.2 ⟨⟨z, hz⟩, hz, hU' z, hU z⟩) (s.app V x) 0 fun z => ?_
  have h' : V ⊓ (U' z ⊓ U z) ≤ U' z := inf_le_right.trans inf_le_left
  have h : V ⊓ (U' z ⊓ U z) ≤ U z := inf_le_right.trans inf_le_right
  change resM Q inf_le_left (s.app V x) = resM Q inf_le_left 0
  rw [map_zero, ← app_resM, eq_repr_smul ⟨_, _, he' z⟩ h' (resM F _ x),
    Scheme.Modules.Hom.app_smul, app_frame s ⟨_, _, he' z⟩ ⟨_, _, he z⟩ h' h,
    H ⟨_, _, he' z⟩ ⟨_, _, he z⟩ z ⟨hU' z, hU z⟩, RingHom.map_zero, zero_smul, smul_zero]
end GlobalTheory.LineHomSec
