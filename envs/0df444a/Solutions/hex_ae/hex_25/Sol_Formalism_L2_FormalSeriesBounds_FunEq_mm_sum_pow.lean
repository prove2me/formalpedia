-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.mm_sum_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:41:55.983237+00:00
-- url     : https://prove2.me/submissions/812aefa8-16da-42b9-8457-8fdb1da2797d

import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
import Definitions.hex_39.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
private theorem v_natCast_nonneg_vf (V : VF C) (m : ℕ) : 0 ≤ V.v (m : C) := by
  induction m with
  | zero => simp [AddValuation.map_zero]
  | succ m ih =>
    rw [Nat.cast_succ]
    refine le_trans (le_min ih ?_) (AddValuation.map_add _ _ _)
    rw [AddValuation.map_one]
private theorem mm_add_of_both {a b : C} (ha : V.MM a) (hb : V.MM b) : V.MM (a + b) := by
  unfold VF.MM at *
  exact lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add _ _ _)
private theorem mm_finset_sum {ι : Type} (s : Finset ι) (a : ι → C) (h : ∀ i ∈ s, V.MM (a i)) :
    V.MM (∑ i ∈ s, a i) := by
  refine Finset.sum_induction a (fun x => V.MM x) (fun x y hx hy => mm_add_of_both hx hy) ?_ h
  unfold VF.MM
  rw [AddValuation.map_zero, ← WithTop.coe_zero]
  exact WithTop.coe_lt_top _
private theorem mm_add_pow_l_sub_pow_l_sub_pow_l {y z : C} (hy : V.Ge 0 y) (hz : V.Ge 0 z) :
    V.MM ((y + z) ^ V.l - y ^ V.l - z ^ V.l) := by
  obtain ⟨n, hn⟩ : ∃ n, V.l = n + 1 := ⟨V.l - 1, (Nat.succ_pred_eq_of_pos V.l_prime.pos).symm⟩
  have hpr : (n + 1).Prime := hn ▸ V.l_prime
  have hvl : V.v ((n + 1 : ℕ) : C) = 1 := by
    rw [← hn]
    exact V.v_l
  rw [hn, add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, one_mul,
    Nat.cast_one]
  have e : ∀ A B D : C, A + B + D - D - B = A := by
    intros
    ring
  rw [e]
  apply mm_finset_sum
  intro m hm
  have hm' : m < n := Finset.mem_range.mp hm
  obtain ⟨q, hq⟩ := hpr.dvd_choose_self (Nat.succ_ne_zero m) (by omega)
  rw [hq, Nat.cast_mul]
  unfold VF.MM
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow,
    AddValuation.map_pow, hvl]
  have h1 : (0 : WithTop ℝ) ≤ (m + 1) • V.v y := nsmul_nonneg (by simpa [VF.Ge] using hy) _
  have h2 : (0 : WithTop ℝ) ≤ (n + 1 - (m + 1)) • V.v z := nsmul_nonneg (by simpa [VF.Ge] using hz) _
  have h3 := v_natCast_nonneg_vf V q
  have h01 : (0 : WithTop ℝ) < 1 := by
    rw [← WithTop.coe_zero, ← WithTop.coe_one, WithTop.coe_lt_coe]
    exact one_pos
  exact lt_of_lt_of_le (lt_of_lt_of_le h01 (le_add_of_nonneg_right h3)) (le_add_of_nonneg_left (add_nonneg h1 h2))
end Formalism.L2.FormalSeriesBounds.FunEq
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution {ι : Type} (s : Finset ι) (a : ι → C) (ha : ∀ i, V.Ge 0 (a i)) :
    V.MM ((∑ i ∈ s, a i) ^ V.l - ∑ i ∈ s, a i ^ V.l) := by
  classical
  refine Finset.induction_on s ?_ (fun x t hx ih => ?_)
  · simp only [Finset.sum_empty, sub_zero]
    rw [zero_pow V.l_prime.ne_zero]
    unfold VF.MM
    rw [AddValuation.map_zero, ← WithTop.coe_zero]
    exact WithTop.coe_lt_top _
  · rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hS : V.Ge 0 (∑ i ∈ t, a i) := by
      unfold VF.Ge
      apply AddValuation.map_le_sum
      intro i _
      exact ha i
    have e : (a x + ∑ i ∈ t, a i) ^ V.l - (a x ^ V.l + ∑ i ∈ t, a i ^ V.l) =
        ((a x + ∑ i ∈ t, a i) ^ V.l - a x ^ V.l - (∑ i ∈ t, a i) ^ V.l) +
          ((∑ i ∈ t, a i) ^ V.l - ∑ i ∈ t, a i ^ V.l) := by
      ring
    rw [e]
    exact mm_add_of_both (mm_add_pow_l_sub_pow_l_sub_pow_l (ha x) hS) ih
end Formalism.L2.FormalSeriesBounds.FunEq
