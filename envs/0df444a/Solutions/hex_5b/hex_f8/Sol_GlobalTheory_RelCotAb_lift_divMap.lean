-- Prove2me | solution 1 for GlobalTheory.RelCotAb.lift_divMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:26:43.112227+00:00
-- url     : https://prove2.me/submissions/9447dc45-7141-4f60-b79b-8bfb733a8dcb

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactUnitPair
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LieVB (omega unitSec dUnit sec sec_hom)
open GlobalTheory.CxForm (relCot dRel)
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory GlobalTheory.RelCotAb
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
namespace GlobalTheory.RelCotAb
theorem _root_.solution {T : Scheme.{0}} {y₀ : T ⟶ S} (x y t : Over.mk y₀ ⟶ A) (h : x * t = y) :
    pullback.lift x.left y.left (by rw [Over.w x, Over.w y]) ≫ divMap A = t.left := by
  have e : lift x y ≫ shear A ≫ snd A A = t := by
    rw [shear, lift_snd, comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, ← h, inv_mul_cancel_left]
  exact congrArg Over.Hom.left e
end GlobalTheory.RelCotAb
