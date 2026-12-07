-- Prove2me | solution 1 for GlobalTheory.CxForm.ArRing.deg_surjective_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:22:49.434747+00:00
-- url     : https://prove2.me/submissions/ad9daf28-b190-485d-9aac-6fa4dc16ae54

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_6c.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConstantOneMemNonvanishing_2c1d0ce2c167870e
import Theorems.hex_5b.hex_08.Thm_GlobalTheory_CxForm_isRegVar_int
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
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
set_option autoImplicit false
noncomputable section
open Set Matrix
open GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.ArRing
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt MvPolynomial
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {D : ℕ} {B : BottChern} {h : IsRegVar p D}
  (R : ArRing B h) (L : HermLB p) {ι : Type} [Fintype ι]
namespace GlobalTheory.CxForm.ArRing
theorem _root_.solution (R : ArRing B isRegVar_int) : Function.Surjective R.deg := fun t =>
  ⟨_, R.degreeFirstChernPow _ t (ArithBase.isSelfInter_trivShift t)⟩
end GlobalTheory.CxForm.ArRing
