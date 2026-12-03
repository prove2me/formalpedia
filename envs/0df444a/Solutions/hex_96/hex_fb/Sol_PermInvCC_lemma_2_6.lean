-- Prove2me | solution 1 for PermInvCC.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:26.133283+00:00
-- url     : https://prove2.me/submissions/4bb96f2d-b5ac-4bd5-96be-3f653087bac1

import Mathlib
import Definitions.hex_b5.hex_19.Def_PermInvCC_jointType
import Definitions.hex_9d.hex_b1.Def_PermInvCC_cutEvents
import Definitions.hex_ff.hex_e7.Def_PermInvCC_hE
import Definitions.hex_06.hex_0b.Def_PermInvCC_hell
import Definitions.hex_26.hex_4f.Def_PermInvCC_J

open MeasureTheory Set
open scoped BigOperators
open PermInvCC

namespace P2MCountFormulaAux

theorem hell_sq {ι : Type} [Fintype ι] (P Q : DensDist ι) :
    hell P Q ^ 2 = (1 / 2 : ℝ) *
      ((Real.sqrt P.pbot - Real.sqrt Q.pbot) ^ 2 +
        ∑ e, ∫ z in Ioi (0 : ℝ),
          (Real.sqrt (P.dens e z) - Real.sqrt (Q.dens e z)) ^ 2) := by
  unfold hell
  apply Real.sq_sqrt
  apply mul_nonneg (by norm_num)
  apply add_nonneg (sq_nonneg _)
  exact Finset.sum_nonneg fun e _ => integral_nonneg fun z => sq_nonneg _

theorem hell_comm {ι : Type} [Fintype ι] (P Q : DensDist ι) :
    hell P Q = hell Q P := by
  have hp : (Real.sqrt P.pbot - Real.sqrt Q.pbot) ^ 2 =
      (Real.sqrt Q.pbot - Real.sqrt P.pbot) ^ 2 := by ring
  have hi : (∑ e, ∫ z in Ioi (0 : ℝ),
      (Real.sqrt (P.dens e z) - Real.sqrt (Q.dens e z)) ^ 2) =
      ∑ e, ∫ z in Ioi (0 : ℝ),
        (Real.sqrt (Q.dens e z) - Real.sqrt (P.dens e z)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro e _
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by ring
  unfold hell
  rw [hp, hi]

theorem exp_integral {r : ℝ} (hr : 0 < r) :
    (∫ z in Ioi (0 : ℝ), Real.exp (-r * z)) = 1 / r := by
  simpa using integral_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) 0

theorem sqrt_density_product (a b w v z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * Real.exp (-w * z)) * Real.sqrt (b * Real.exp (-v * z)) =
      (Real.sqrt a * Real.sqrt b) * Real.exp (-((w + v) / 2) * z) := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb, ← Real.exp_half, ← Real.exp_half]
  calc
    (Real.sqrt a * Real.exp ((-w * z) / 2)) *
        (Real.sqrt b * Real.exp ((-v * z) / 2)) =
        (Real.sqrt a * Real.sqrt b) *
          (Real.exp ((-w * z) / 2) * Real.exp ((-v * z) / 2)) := by ring
    _ = (Real.sqrt a * Real.sqrt b) * Real.exp (-((w + v) / 2) * z) := by
      rw [← Real.exp_add]
      congr 2
      ring

theorem density_square_integral (a b w v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 < w) (hv : 0 < v) :
    (∫ z in Ioi (0 : ℝ),
      (Real.sqrt (a * Real.exp (-w * z)) -
        Real.sqrt (b * Real.exp (-v * z))) ^ 2) =
      a / w + b / v - (4 * Real.sqrt a * Real.sqrt b) / (w + v) := by
  have hm : 0 < (w + v) / 2 := by linarith
  have hA := (exp_neg_integrableOn_Ioi 0 hw).const_mul a
  have hB := (exp_neg_integrableOn_Ioi 0 hv).const_mul b
  have hC := (exp_neg_integrableOn_Ioi 0 hm).const_mul
    (2 * Real.sqrt a * Real.sqrt b)
  have hAB : Integrable (fun z : ℝ =>
      a * Real.exp (-w * z) + b * Real.exp (-v * z))
      (volume.restrict (Ioi (0 : ℝ))) := hA.add hB
  have hfun : (fun z : ℝ =>
      (Real.sqrt (a * Real.exp (-w * z)) -
        Real.sqrt (b * Real.exp (-v * z))) ^ 2) =
      fun z : ℝ => a * Real.exp (-w * z) + b * Real.exp (-v * z) -
        (2 * Real.sqrt a * Real.sqrt b) * Real.exp (-((w + v) / 2) * z) := by
    funext z
    have hp := sqrt_density_product a b w v z ha hb
    have hsa := Real.sq_sqrt (mul_nonneg ha (Real.exp_pos (-w * z)).le)
    have hsb := Real.sq_sqrt (mul_nonneg hb (Real.exp_pos (-v * z)).le)
    nlinarith
  rw [hfun, integral_sub hAB hC, integral_add hA hB]
  simp only [integral_const_mul, exp_integral hw, exp_integral hv, exp_integral hm]
  field_simp [ne_of_gt hw, ne_of_gt hv, ne_of_gt (add_pos hw hv)]
  <;> ring

theorem count_zero_left {ι : Type} [Fintype ι] (W V : ι → ℝ)
    (hW : ∀ e, 0 ≤ W e) (hV : ∀ e, 0 ≤ V e) (hw : ∑ e, W e = 0) :
    hell (J W hW) (J V hV) ^ 2 =
      (∑ e, (Real.sqrt (W e) - Real.sqrt (V e)) ^ 2) /
        (∑ e, W e + ∑ e, V e) := by
  classical
  have hWzero : ∀ e, W e = 0 := by
    intro e
    have hle : W e ≤ ∑ i, W i :=
      Finset.single_le_sum (fun i _ => hW i) (Finset.mem_univ e)
    linarith [hW e]
  by_cases hv : ∑ e, V e = 0
  · have hVzero : ∀ e, V e = 0 := by
      intro e
      have hle : V e ≤ ∑ i, V i :=
        Finset.single_le_sum (fun i _ => hV i) (Finset.mem_univ e)
      linarith [hV e]
    simp [hell_sq, J, hw, hv, hWzero, hVzero]
  · have hvpos : 0 < ∑ e, V e :=
      lt_of_le_of_ne (Finset.sum_nonneg fun e _ => hV e) (Ne.symm hv)
    have hnum : (∑ e, (Real.sqrt (W e) - Real.sqrt (V e)) ^ 2) =
        ∑ e, V e := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hWzero e, Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt (hV e)]
    have hint : ∀ e, (∫ z in Ioi (0 : ℝ),
        Real.sqrt (V e * Real.exp (-(∑ i, V i) * z)) ^ 2) =
          V e / (∑ i, V i) := by
      intro e
      calc
        _ = ∫ z in Ioi (0 : ℝ), V e * Real.exp (-(∑ i, V i) * z) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun z =>
            Real.sq_sqrt (mul_nonneg (hV e) (Real.exp_pos _).le)
        _ = V e / (∑ i, V i) := by
          rw [integral_const_mul, exp_integral hvpos]
          ring
    have hsum : (∑ e, V e / (∑ i, V i)) =
        (∑ e, V e) / (∑ e, V e) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hnum, hw, zero_add, div_self hv, hell_sq]
    simp only [J, if_pos hw, if_neg hv, Real.sqrt_one, Real.sqrt_zero,
      sub_zero, zero_sub, neg_sq, one_pow]
    rw [Finset.sum_congr rfl (fun e _ => hint e), hsum, div_self hv]
    norm_num

theorem count_formula {ι : Type} [Fintype ι] (W V : ι → ℝ)
    (hW : ∀ e, 0 ≤ W e) (hV : ∀ e, 0 ≤ V e) :
    hell (J W hW) (J V hV) ^ 2 =
      (∑ e, (Real.sqrt (W e) - Real.sqrt (V e)) ^ 2) /
        (∑ e, W e + ∑ e, V e) := by
  classical
  by_cases hw : ∑ e, W e = 0
  · exact count_zero_left W V hW hV hw
  by_cases hv : ∑ e, V e = 0
  · rw [hell_comm]
    have h := count_zero_left V W hV hW hv
    have hn : (∑ e, (Real.sqrt (V e) - Real.sqrt (W e)) ^ 2) =
        ∑ e, (Real.sqrt (W e) - Real.sqrt (V e)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro e _
      ring
    simpa only [hn, add_comm] using h
  have hwpos : 0 < ∑ e, W e :=
    lt_of_le_of_ne (Finset.sum_nonneg fun e _ => hW e) (Ne.symm hw)
  have hvpos : 0 < ∑ e, V e :=
    lt_of_le_of_ne (Finset.sum_nonneg fun e _ => hV e) (Ne.symm hv)
  have hval : hell (J W hW) (J V hV) ^ 2 = (1 / 2 : ℝ) *
      (∑ e, (W e / (∑ i, W i) + V e / (∑ i, V i) -
        (4 * Real.sqrt (W e) * Real.sqrt (V e)) / (∑ i, W i + ∑ i, V i))) := by
    rw [hell_sq]
    simp only [J, if_neg hw, if_neg hv, Real.sqrt_zero, sub_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    exact density_square_integral (W e) (V e) (∑ i, W i) (∑ i, V i)
      (hW e) (hV e) hwpos hvpos
  have hnum : (∑ e, (Real.sqrt (W e) - Real.sqrt (V e)) ^ 2) =
      (∑ e, W e) + (∑ e, V e) - 2 * (∑ e, Real.sqrt (W e) * Real.sqrt (V e)) := by
    calc
      _ = ∑ e, (W e + V e - 2 * (Real.sqrt (W e) * Real.sqrt (V e))) := by
        apply Finset.sum_congr rfl
        intro e _
        nlinarith [Real.sq_sqrt (hW e), Real.sq_sqrt (hV e)]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross : (∑ e, 4 * Real.sqrt (W e) * Real.sqrt (V e)) =
      4 * (∑ e, Real.sqrt (W e) * Real.sqrt (V e)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hsum : (∑ e, (W e / (∑ i, W i) + V e / (∑ i, V i) -
        (4 * Real.sqrt (W e) * Real.sqrt (V e)) / (∑ i, W i + ∑ i, V i))) =
      (∑ e, W e) / (∑ e, W e) + (∑ e, V e) / (∑ e, V e) -
        (4 * (∑ e, Real.sqrt (W e) * Real.sqrt (V e))) /
          (∑ e, W e + ∑ e, V e) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      div_eq_mul_inv, ← Finset.sum_mul, hcross]
  rw [hval, hsum, hnum, div_self hw, div_self hv]
  field_simp [ne_of_gt (add_pos hwpos hvpos)]
  <;> ring

end P2MCountFormulaAux

theorem solution :
    (∀ (ι : Type) [Fintype ι] (W V : ι → ℝ) (hW : ∀ e, 0 ≤ W e) (hV : ∀ e, 0 ≤ V e),
      hell (J W hW) (J V hV) ^ 2 =
        (∑ e, (Real.sqrt (W e) - Real.sqrt (V e)) ^ 2) /
          (∑ e, W e + ∑ e, V e)) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ E ∈ cutEvents q, ∀ T U : Fin q → Fin q → ℕ,
      (∀ a, rowMargin T a = rowMargin U a) → (∀ b, colMargin T b = colMargin U b) →
      hell (JE E T) (JE E U) = hE E T U) := by
  constructor
  · intro ι inst W V hW hV
    exact P2MCountFormulaAux.count_formula W V hW hV
  · intro q hq E hE_mem T U hrow hcol
    classical
    have hsum (f : Fin q × Fin q → ℝ) :
        (∑ e : E, f e.val) = ∑ e ∈ E, f e := by
      refine Finset.sum_bij (fun (e : E) _ => e.val) ?_ ?_ ?_ ?_
      · intro e _
        exact e.property
      · intro e _ e' _ h
        exact Subtype.ext h
      · intro e he
        exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
      · intro e _
        rfl
    have hsumT : (∑ e : E, (T e.val.1 e.val.2 : ℝ)) = (cellSum E T : ℝ) := by
      simpa only [cellSum, Nat.cast_sum] using hsum (fun e => (T e.1 e.2 : ℝ))
    have hsumU : (∑ e : E, (U e.val.1 e.val.2 : ℝ)) = (cellSum E U : ℝ) := by
      simpa only [cellSum, Nat.cast_sum] using hsum (fun e => (U e.1 e.2 : ℝ))
    have hsumSq := hsum (fun e =>
      (Real.sqrt (T e.1 e.2 : ℝ) - Real.sqrt (U e.1 e.2 : ℝ)) ^ 2)
    have hsquare := P2MCountFormulaAux.count_formula
      (fun e : E => (T e.val.1 e.val.2 : ℝ))
      (fun e : E => (U e.val.1 e.val.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    change hell (JE E T) (JE E U) ^ 2 = _ at hsquare
    rw [hsumSq, hsumT, hsumU] at hsquare
    calc
      hell (JE E T) (JE E U) = Real.sqrt (hell (JE E T) (JE E U) ^ 2) :=
        (Real.sqrt_sq (show 0 ≤ hell (JE E T) (JE E U) from Real.sqrt_nonneg _)).symm
      _ = hE E T U := by
        rw [hsquare]
        rfl
