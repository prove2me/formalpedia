-- Prove2me | solution 1 for GlobalTheory.LineHomSec.vanishesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:48.131003+00:00
-- url     : https://prove2.me/submissions/016d0376-0650-4cb8-a59b-758b2ff8e37d

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ec.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecDetDualTensorSupport
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_Cartier_mem_nonzeroLocus_iff
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
theorem _root_.solution (hF : IsVB F 1) {z : X} (hz : z ∉ nonzeroLocus (sec s)) : VanishesAt s z := by
  intro U t e b hU he hb hzb
  obtain ⟨U', e', hU', he'⟩ := hF z
  let c' : Chart F 1 := ⟨_, _, he'⟩
  let c : Chart Q 1 := ⟨_, _, he⟩
  have hm : z ∈ c'.U ⊓ c.U := ⟨hU', hU⟩
  refine hz ((mem_nonzeroLocus_iff (sec s) (c', c) hm).2 ?_)
  have h' : c'.U ⊓ c.U ≤ c'.U := inf_le_left
  have h : c'.U ⊓ c.U ≤ c.U := inf_le_right
  have e₁ := congrArg (resM Q h) hb
  rw [← app_resM, eq_repr_smul c' h' (resM F _ t), Scheme.Modules.Hom.app_smul,
    app_frame s c' c h' h, LB.resG_self, smul_smul, resM_smul] at e₁
  have e₂ := smul_cancel c h e₁
  have : z ∈ X.basicOpen (resG X h b) := by
    have := X.basicOpen_res b (homOfLE h).op
    exact this.ge ⟨hm, hzb⟩
  rw [← e₂, Scheme.basicOpen_mul] at this
  exact this.2
end GlobalTheory.LineHomSec
