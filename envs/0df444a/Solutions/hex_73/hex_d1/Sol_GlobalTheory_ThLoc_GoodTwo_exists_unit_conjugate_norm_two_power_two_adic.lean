-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.exists_unit_conjugate_norm_two_power_two_adic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:23:32.365909+00:00
-- url     : https://prove2.me/submissions/e1d80ef9-e27d-48ee-8d1f-a8ab8732deda

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_61.hex_a5.Thm_GlobalTheory_ThLoc_GoodTwo_norm_two_lt_one
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_ThLoc_GoodTwo_norm_odd_eq_one
import Theorems.hex_da.hex_a4.Thm_GlobalTheory_ThLoc_GoodTwo_omegaK_add_conj
import Theorems.hex_62.hex_70.Thm_GlobalTheory_ThLoc_GoodTwo_omegaK_sq_four
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open Formalism.L2.Th1.CM (omegaK)
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution : UnitChoice := by
  intro d hd h x y hh hy hxy ι
  set q := (d + 1) / 4 with hqdef
  set ω := omegaK d with hωdef
  have hs := omegaK_add_conj d
  have hc : conj ω = 1 - ω := by linear_combination hs
  have hsq : 4 * ω ^ 2 = 4 * ω - (1 + d) := omegaK_sq_four d
  have hq4 : 4 * (q : ℂ) = 1 + d := by
    have h4 : 4 * q = d + 1 := by omega
    have := congrArg (Nat.cast (R := ℂ)) h4
    rw [Nat.cast_mul, Nat.cast_add] at this
    push_cast at this
    linear_combination this
  set a := ι ((x : ℂ) + (y : ℂ) * ω) with ha_def
  set b := ι ((x : ℂ) + (y : ℂ) * conj ω) with hb_def
  have hsum : a + b = ((2 * x + y : ℤ) : ℂ_[2]) := by
    rw [ha_def, hb_def, ← map_add, hc,
      show ((x : ℂ) + y * ω + (x + y * (1 - ω))) = ((2 * x + y : ℤ) : ℂ) by push_cast; ring]
    exact map_intCast ι _
  have hprod : a * b = 2 ^ h := by
    have hx := congrArg (Int.cast (R := ℂ)) hxy
    push_cast at hx
    rw [ha_def, hb_def, ← map_mul,
      show ((x : ℂ) + y * ω) * (x + y * conj ω) = 2 ^ h by
        rw [hc]
        linear_combination hx + (-(y : ℂ) ^ 2 / 4) * hsq + (-(y : ℂ) ^ 2 / 4) * hq4]
    rw [map_pow, map_ofNat]
  have hodd : Odd (2 * x + y) := by
    rcases hy with ⟨k, rfl⟩; exact ⟨x + k, by ring⟩
  have hn1 : ‖a + b‖ = 1 := by rw [hsum]; exact norm_odd_eq_one _ hodd
  have hlt : ‖a‖ * ‖b‖ < 1 := by
    rw [← norm_mul, hprod, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) norm_two_lt_one hh.ne'
  by_cases ha : ‖a‖ < 1
  · refine ⟨(x : ℂ) + y * conj ω, Or.inr rfl, ?_⟩
    show ‖b‖ = 1
    have e : b = (a + b) + (-a) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hn1]; exact ha.ne'),
      norm_neg, hn1]
    exact max_eq_left ha.le
  · have hb : ‖b‖ < 1 := by
      have ha' := not_lt.mp ha; nlinarith [norm_nonneg b]
    refine ⟨(x : ℂ) + y * ω, Or.inl rfl, ?_⟩
    show ‖a‖ = 1
    have e : a = (a + b) + (-b) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hn1]; exact hb.ne'),
      norm_neg, hn1]
    exact max_eq_left hb.le
end GlobalTheory.ThLoc.GoodTwo
