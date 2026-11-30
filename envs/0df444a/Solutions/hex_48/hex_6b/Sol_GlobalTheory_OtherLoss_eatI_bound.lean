-- Prove2me | solution 1 for GlobalTheory.OtherLoss.eatI_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:53:09.153665+00:00
-- url     : https://prove2.me/submissions/a099e3f5-af94-4e8c-a040-330ca6568b5e

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_b4.hex_9a.Def_Development_AutomorphicArithmetic_OrbitLabellings_TwoPowDvdSubOrAddOneOfOddAddOrderOfHP
import Definitions.hex_9a.hex_d0.Def_Development_AutomorphicArithmetic_OrbitLabellings_SumLogDivCubeLeOfTwoPowDvd
import Definitions.hex_75.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OtherLossSum
import Theorems.hex_22.hex_00.Thm_GlobalTheory_OtherLoss_nums
import Theorems.hex_3c.hex_3b.Thm_GlobalTheory_OtherLoss_wPl_bounds
import Theorems.hex_41.hex_f1.Thm_GlobalTheory_OtherLoss_card_le_f
import Theorems.hex_9a.hex_84.Thm_GlobalTheory_OtherLoss_nP_le_f
import Theorems.hex_c8.hex_67.Thm_GlobalTheory_OtherLoss_gam_bounds
import Theorems.hex_c1.hex_7a.Thm_GlobalTheory_OtherLoss_first_term
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.OtherLoss
open Formalism.MainNotions.G
set_option maxHeartbeats 800000
namespace GlobalTheory.OtherLoss
theorem _root_.solution {D : D7} {L : SizeData₂ D} (h : SizesAt L) {K : Consts} {c : ErrC} (h1 : K.dl1 = 5) (h2 : K.dl2 = 4)
    (h3 : c.c6 = 12) {j : ℕ} (hj : j ∈ SizeData₂.lifts D) {p : ℕ} (hp : 2 ≤ p) (hpb : (p : ℝ) ≤ L.sc.b) :
    |EatI L K c j p - EatX L c j p| * Real.log p ≤
      126 * (D.R.f * D.R.m * L.sc.b) * (Real.log p / p) + 46 * (D.R.f * L.etaSz * L.sc.L) := by
  obtain ⟨-, hSb, -, -, hN2, hN4, hLη, hfη, h2x, -⟩ := nums h
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
  have hx1 := L.sc.one_lt_alt
  have hb : 0 < L.sc.b := Real.exp_pos _
  have hL : 1 ≤ L.sc.L := Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
  have hmn := D.R.two_le_m
  have hkn := D.R.m_add_three_le_k
  have hmfn : D.R.m ≤ D.R.f := D.R.m_le_f
  have hm : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (by omega : 1 ≤ D.R.m)
  have hf : (1 : ℝ) ≤ D.R.f := by exact_mod_cast (by omega : 1 ≤ D.R.f)
  have hN : (1 : ℝ) ≤ Nm D := by
    unfold Nm
    exact_mod_cast (by unfold Ranks.N; omega : 1 ≤ D.R.N D.R.m)
  have hη := L.etaSz_pos
  have hS := L.Sc_pos
  have hηb : L.etaSz ≤ L.sc.b := (le_mul_of_one_le_left hη.le hf).trans hfη
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hl2 : 1 / 2 ≤ Real.log p := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) hp2
    linarith
  have hl0 : 0 < Real.log p := by linarith
  have hlogb : Real.log L.sc.b = L.sc.L := Real.log_exp _
  have hlL : Real.log p ≤ L.sc.L := hlogb ▸ Real.log_le_log hp0 hpb
  obtain ⟨g0, g1⟩ := gam_bounds hp
  have hfb : D.R.f * L.sc.b ≤ D.R.f * D.R.m * L.sc.b := by
    have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ D.R.f * L.sc.b)
    linarith
  have ha1 : 1 ≤ L.sc.a := one_le_mul_of_one_le_of_one_le hx1.le (by linarith)
  have ha2 : 2 * L.sc.a ≤ L.sc.b ^ 2 := by
    unfold Scale.a
    have := mul_le_mul_of_nonneg_right h2x hb.le
    linarith only [this]
  have la0 : 0 ≤ Real.log (2 * L.sc.a) := Real.log_nonneg (by linarith)
  have la1 : Real.log (2 * L.sc.a) ≤ 2 * L.sc.L := by
    have := Real.log_le_log (by linarith) ha2
    rw [Real.log_pow, hlogb] at this
    exact_mod_cast this
  have hnP1 : (1 : ℝ) ≤ nP D p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hnP2 : (nP D p : ℝ) ≤ D.R.f := by exact_mod_cast nP_le_f D p
  have hq1 : 1 ≤ 4 * (nP D p : ℝ) * Nm D * L.sc.a :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hN) ha1
  have lq0 : 0 ≤ Real.log (4 * (nP D p : ℝ) * Nm D * L.sc.a) := Real.log_nonneg hq1
  have lq1 : Real.log (4 * (nP D p : ℝ) * Nm D * L.sc.a) ≤ 3 * L.sc.L := by
    have a1 : (nP D p : ℝ) * (4 * Nm D) ≤ D.R.f * L.etaSz := mul_le_mul hnP2 hN4 (by linarith) (by linarith)
    have a2 : (nP D p : ℝ) * (4 * Nm D) * L.sc.a ≤ L.sc.b * L.sc.b ^ 2 :=
      mul_le_mul (a1.trans hfη) (by linarith) (by linarith) hb.le
    have a3 : 4 * (nP D p : ℝ) * Nm D * L.sc.a ≤ L.sc.b ^ 3 := by linarith
    have := Real.log_le_log (by linarith) a3
    rw [Real.log_pow, hlogb] at this
    exact_mod_cast this
  have cT := card_le_f D (topsBC D p)
  have cK := card_le_f D (kindBC D p)
  have hNN : (D.R.N (j - 1) : ℝ) * (D.R.N j : ℝ) ≤ L.etaSz := by
    have mono : ∀ i, i ≤ D.R.m → (D.R.N i : ℝ) ≤ Nm D := fun i hi => by
      unfold Nm Ranks.N
      exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
    have := mul_le_mul (mono (j - 1) (by omega)) (mono j hj2) (Nat.cast_nonneg _) (by linarith)
    linarith only [this, hN2]
  have t1 := first_term h hj hp
  have t2 : gam p * ((topsBC D p).card : ℝ) * (L.sc.b + L.etaSz + 1 + 3 * L.Sc) ≤
      12 * (D.R.f * D.R.m * L.sc.b) / p := by
    calc _ ≤ 2 / p * D.R.f * (6 * L.sc.b) :=
          mul_le_mul (mul_le_mul g1 cT (Nat.cast_nonneg _) (by positivity)) (by linarith) (by linarith) (by positivity)
      _ = 12 * (D.R.f * L.sc.b) / p := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hp0.le
  have s0 : 0 ≤ ∑ z ∈ kindBC D p, wPl D j z := Finset.sum_nonneg fun z _ => (wPl_bounds h hj z).1
  have t3 : 12 * (∑ z ∈ kindBC D p, wPl D j z) / (p : ℝ) ≤ 108 * (D.R.f * D.R.m * L.sc.b) / p := by
    refine div_le_div_of_nonneg_right ?_ hp0.le
    have a := Finset.sum_le_card_nsmul _ _ _ (fun z (_ : z ∈ kindBC D p) => (wPl_bounds h hj z).2.1)
    rw [nsmul_eq_mul] at a
    have a2 := mul_le_mul_of_nonneg_right cK (by positivity : 0 ≤ 9 * L.sc.b)
    linarith
  have t4 : ((kindBC D p).card : ℝ) * (D.R.N (j - 1) : ℝ) * (D.R.N j : ℝ) *
      (Real.logb p (4 * (nP D p : ℝ) * Nm D * L.sc.a) + 1) * Real.log p ≤ 4 * (D.R.f * L.etaSz * L.sc.L) := by
    have e : ((kindBC D p).card : ℝ) * (D.R.N (j - 1) : ℝ) * (D.R.N j : ℝ) *
      (Real.logb p (4 * (nP D p : ℝ) * Nm D * L.sc.a) + 1) * Real.log p =
      ((kindBC D p).card : ℝ) * ((D.R.N (j - 1) : ℝ) * (D.R.N j : ℝ)) *
      (Real.log (4 * (nP D p : ℝ) * Nm D * L.sc.a) + Real.log p) := by
      unfold Real.logb
      field_simp
    rw [e]
    calc _ ≤ D.R.f * L.etaSz * (4 * L.sc.L) :=
          mul_le_mul (mul_le_mul cK hNN (by positivity) (by positivity)) (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  have t5 : 5 * ((kindBC D p).card : ℝ) * Nm D ^ 2 * Real.logb p (2 * L.sc.a) * Real.log p ≤
      10 * (D.R.f * L.etaSz * L.sc.L) := by
    have e : 5 * ((kindBC D p).card : ℝ) * Nm D ^ 2 * Real.logb p (2 * L.sc.a) * Real.log p =
        5 * (((kindBC D p).card : ℝ) * Nm D ^ 2 * Real.log (2 * L.sc.a)) := by
      unfold Real.logb
      field_simp
    rw [e]
    have : ((kindBC D p).card : ℝ) * Nm D ^ 2 * Real.log (2 * L.sc.a) ≤ D.R.f * L.etaSz * (2 * L.sc.L) :=
      mul_le_mul (mul_le_mul cK hN2 (by positivity) (by positivity)) la1 la0 (by positivity)
    linarith
  have t6 : 4 * ((topsBC D p).card : ℝ) * Real.logb p (2 * L.sc.a) ^ 2 * Real.log p ≤
      32 * (D.R.f * L.etaSz * L.sc.L) := by
    have e : 4 * ((topsBC D p).card : ℝ) * Real.logb p (2 * L.sc.a) ^ 2 * Real.log p =
        4 * (((topsBC D p).card : ℝ) * (Real.log (2 * L.sc.a) / Real.log p) * Real.log (2 * L.sc.a)) := by
      unfold Real.logb
      field_simp
    rw [e]
    have a : Real.log (2 * L.sc.a) / Real.log p ≤ 4 * L.etaSz := by
      rw [div_le_iff₀ hl0]
      have := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ 4 * L.etaSz)
      linarith only [this, la1, hLη]
    have : ((topsBC D p).card : ℝ) * (Real.log (2 * L.sc.a) / Real.log p) * Real.log (2 * L.sc.a) ≤
        D.R.f * (4 * L.etaSz) * (2 * L.sc.L) :=
      mul_le_mul (mul_le_mul cT a (by positivity) (by positivity)) la1 la0 (by positivity)
    linarith
  have lb1 : 0 ≤ Real.logb p (2 * L.sc.a) := div_nonneg la0 hl0.le
  have lb2 : 0 ≤ Real.logb p (4 * (nP D p : ℝ) * Nm D * L.sc.a) := div_nonneg lq0 hl0.le
  have m0 : 0 ≤ max 0 ((∑ z ∈ kindA D p, FOrb D j p z) / (nP D p : ℝ)) := le_max_left _ _
  have u1 := mul_le_mul_of_nonneg_right (add_le_add (add_le_add t1 t2) t3) hl0.le
  have e : (6 * (D.R.f * D.R.m * L.sc.b) / p + 12 * (D.R.f * D.R.m * L.sc.b) / p +
      108 * (D.R.f * D.R.m * L.sc.b) / p) * Real.log p = 126 * (D.R.f * D.R.m * L.sc.b) * (Real.log p / p) := by ring
  rw [e] at u1
  unfold EatI
  rw [add_sub_cancel_right, h1, h2, h3, abs_of_nonneg (by positivity)]
  linarith only [u1, t4, t5, t6]
end GlobalTheory.OtherLoss
