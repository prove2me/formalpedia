-- Prove2me | solution 1 for GlobalTheory.PadicRootNorm.card_filter_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:33:06.574325+00:00
-- url     : https://prove2.me/submissions/c49cf245-3c46-4408-988a-0ad344339e37

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_20.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNormProdAevalEq
import Theorems.hex_ce.hex_9a.Thm_GlobalTheory_PadicRootNorm_eventually_norm_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_2c.hex_d0.Thm_GlobalTheory_TorusQuotientLift_Graded_mem_map
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PadicRootNorm
open Polynomial Filter Topology
variable {l : ℕ} [Fact l.Prime]
open Classical
namespace GlobalTheory.PadicRootNorm
theorem _root_.solution (s t : Multiset (PadicAlgCl l))
    (h : ∀ F : ℚ_[l][X], ‖(s.map fun a => aeval a F).prod‖ = ‖(t.map fun a => aeval a F).prod‖)
    (M : ℚ_[l][X]) :
    (s.filter fun a => aeval a M = 0).card = (t.filter fun a => aeval a M = 0).card := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_norm_prod s M).and (eventually_norm_prod t M))
  set x := ‖(l : ℚ_[l])‖ with hxdef
  have hx0 : 0 < x := norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hx1 : x < 1 := Padic.norm_p_lt_one
  set k := (s.filter fun a => aeval a M = 0).card
  set k' := (t.filter fun a => aeval a M = 0).card
  set c := ((s.filter fun a => ¬ aeval a M = 0).map fun a => ‖aeval a M‖).prod
  set c' := ((t.filter fun a => ¬ aeval a M = 0).map fun a => ‖aeval a M‖).prod
  have hc' : 0 < c' := Multiset.prod_pos fun y hy => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact norm_pos_iff.2 (Multiset.mem_filter.1 ha).2
  have e1 : x ^ (N * k) * c = x ^ (N * k') * c' := by
    rw [← (hN N le_rfl).1, ← (hN N le_rfl).2, h]
  have e2 : x ^ ((N + 1) * k) * c = x ^ ((N + 1) * k') * c' := by
    rw [← (hN (N + 1) (Nat.le_succ N)).1, ← (hN (N + 1) (Nat.le_succ N)).2, h]
  have e3 : x ^ k * (x ^ (N * k') * c') = x ^ k' * (x ^ (N * k') * c') := by
    calc x ^ k * (x ^ (N * k') * c') = x ^ k * (x ^ (N * k) * c) := by rw [e1]
      _ = x ^ ((N + 1) * k) * c := by rw [← _root_.mul_assoc, ← pow_add]; congr 2; ring
      _ = x ^ ((N + 1) * k') * c' := e2
      _ = x ^ k' * (x ^ (N * k') * c') := by rw [← _root_.mul_assoc, ← pow_add]; congr 2; ring
  have hne : x ^ (N * k') * c' ≠ 0 := by positivity
  exact pow_right_injective₀ hx0 hx1.ne (mul_right_cancel₀ hne e3)
end GlobalTheory.PadicRootNorm
