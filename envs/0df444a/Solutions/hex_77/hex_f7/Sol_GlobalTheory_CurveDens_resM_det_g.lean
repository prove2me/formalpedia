-- Prove2me | solution 1 for GlobalTheory.CurveDens.resM_det_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:13:53.55381+00:00
-- url     : https://prove2.me/submissions/64f7e9e4-fef2-480b-8c39-d99a872c61f9

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_8b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricRestrictionVanishingLocus
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurveDens
variable {X Z : Scheme.{0}}
namespace GlobalTheory.CurveDens
theorem _root_.solution {F : X.Modules} (c c' : Chart F 1) :
    resM F (inf_le_right : c.U ⊓ c'.U ≤ c'.U) (c'.e 0) =
      Units.val (α := Γ(X, c.U ⊓ c'.U)) ((det F 1).g c c') • resM F (inf_le_left : c.U ⊓ c'.U ≤ c.U) (c.e 0) := by
  have e : Units.val (α := Γ(X, c.U ⊓ c'.U)) ((det F 1).g c c') = (c.isFrame.basis inf_le_left).det fun i => resM F inf_le_right (c'.e i) :=
    c.isFrame.val_detUnit c'.isFrame inf_le_left inf_le_right
  rw [e, Module.Basis.det_apply, Matrix.det_unique, Module.Basis.toMatrix_apply]
  have := (c.isFrame.basis (inf_le_left : c.U ⊓ c'.U ≤ c.U)).sum_repr (resM F inf_le_right (c'.e 0))
  rw [Fintype.sum_unique, IsFrame.basis_apply] at this
  exact this.symm
end GlobalTheory.CurveDens
