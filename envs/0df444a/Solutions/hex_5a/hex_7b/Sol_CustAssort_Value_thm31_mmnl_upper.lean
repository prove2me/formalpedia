-- Prove2me | solution 1 for CustAssort.Value.thm31_mmnl_upper
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:43:40.1049+00:00
-- url     : https://prove2.me/submissions/9238d61c-abfb-4789-9d5f-7905cdbe35b2

import Definitions.hex_d0.hex_26.Def_CustAssort_Value_Setting
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace Round3Cust
open CustAssort.AugGreedy (rev fj fC)
open CustAssort.Value (vI revI thetaI alpha feasible aStar bStar)

lemma half_le (α A x : ℝ) (hα : 0 ≤ α) (hA : 0 < A) (hx : 1 ≤ x) :
    α / 2 ≤ α / A * (A * x / (x + 1)) := by
  have h1 : α / A * (A * x / (x + 1)) = α * x / (x + 1) := by
    field_simp
  rw [h1, div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

lemma sum_inv_pos (a : ℝ) (ha : 0 < a) (m : ℕ) (hm : 1 ≤ m) :
    0 < ∑ j : Fin m, 1 / a ^ (j.val + 1) := by
  apply Finset.sum_pos (fun j _ => by positivity)
  exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

lemma alpha_pos (a : ℝ) (ha : 0 < a) (m : ℕ) (hm : 1 ≤ m) : 0 < alpha a m := by
  unfold alpha
  exact inv_pos.mpr (sum_inv_pos a ha m hm)

lemma vI_nonneg (b : ℝ) (hb : 0 ≤ b) (m : ℕ) (i j : Fin m) : 0 ≤ vI b m i j := by
  unfold vI; split_ifs <;> positivity

lemma vI_diag (b : ℝ) (m : ℕ) (j : Fin m) : vI b m j j = b ^ (m - j.val) := by
  simp [vI]

lemma term_le (a b α : ℝ) (m : ℕ) (ha : 1 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) (i j : Fin m) :
    α / a ^ (j.val + 1) * (a ^ (i.val + 1) * vI b m i j) ≤
      α / a * vI b m i j + (if i = j then α * vI b m j j else 0) := by
  have ha0 : 0 < a := by linarith
  rcases lt_trichotomy i j with h | h | h
  · simp only [if_neg (ne_of_lt h), add_zero]
    have hv := vI_nonneg b hb m i j
    have hpow : a ^ (i.val + 1) * a ≤ a ^ (j.val + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ ha (by have := Fin.lt_def.mp h; omega)
    have key : α / a ^ (j.val + 1) * a ^ (i.val + 1) ≤ α / a := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ha0]
      calc α * a ^ (i.val + 1) * a = α * (a ^ (i.val + 1) * a) := by ring
        _ ≤ α * a ^ (j.val + 1) := mul_le_mul_of_nonneg_left hpow hα
    calc α / a ^ (j.val + 1) * (a ^ (i.val + 1) * vI b m i j)
        = (α / a ^ (j.val + 1) * a ^ (i.val + 1)) * vI b m i j := by ring
      _ ≤ α / a * vI b m i j := mul_le_mul_of_nonneg_right key hv
  · subst h
    simp only [if_true]
    have hv := vI_nonneg b hb m i i
    have h1 : α / a ^ (i.val + 1) * (a ^ (i.val + 1) * vI b m i i) = α * vI b m i i := by
      field_simp
    rw [h1]
    have : 0 ≤ α / a * vI b m i i := by positivity
    linarith
  · have hv : vI b m i j = 0 := by
      unfold vI; rw [if_neg]; exact not_le.mpr h
    simp [hv, ne_of_gt h]

lemma rev_le (a b : ℝ) (m : ℕ) (ha : 1 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ alpha a m)
    (S : Finset (Fin m)) (j : Fin m) :
    thetaI a m j * rev (vI b m) (revI a m) j S ≤
      alpha a m / a + alpha a m *
        (if j ∈ S then b ^ (m - j.val) / (∑ i ∈ S, vI b m i j + 1) else 0) := by
  have hsnn : 0 ≤ ∑ i ∈ S, vI b m i j := Finset.sum_nonneg (fun i _ => vI_nonneg b hb m i j)
  have hD : 0 < ∑ i ∈ S, vI b m i j + 1 := by linarith
  have hnum : thetaI a m j * ∑ i ∈ S, revI a m i * vI b m i j ≤
      alpha a m / a * ∑ i ∈ S, vI b m i j +
        (if j ∈ S then alpha a m * b ^ (m - j.val) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ i ∈ S, thetaI a m j * (revI a m i * vI b m i j)
        ≤ ∑ i ∈ S, (alpha a m / a * vI b m i j +
            (if i = j then alpha a m * vI b m j j else 0)) :=
          Finset.sum_le_sum (fun i _ => term_le a b (alpha a m) m ha hb hα i j)
      _ = ∑ i ∈ S, alpha a m / a * vI b m i j +
            (if j ∈ S then alpha a m * b ^ (m - j.val) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', vI_diag]
  have ha0 : 0 ≤ alpha a m / a := div_nonneg hα (by linarith)
  unfold rev ChoiceCDLP.MNL.mnlObjective
  rw [← mul_div_assoc, div_le_iff₀ hD]
  by_cases hj : j ∈ S
  · simp only [hj, if_true] at hnum ⊢
    have e : (alpha a m / a + alpha a m * (b ^ (m - j.val) / (∑ i ∈ S, vI b m i j + 1))) *
        (∑ i ∈ S, vI b m i j + 1) =
        alpha a m / a * ∑ i ∈ S, vI b m i j + alpha a m / a +
          alpha a m * b ^ (m - j.val) := by
      field_simp
    rw [e]
    linarith
  · simp only [hj, if_false] at hnum ⊢
    nlinarith

lemma diag_le (m : ℕ) (b : ℝ) (hb1 : 1 ≤ b) (hbm : (m : ℝ) - 1 ≤ b) (S : Finset (Fin m)) :
    ∑ j ∈ S, b ^ (m - j.val) / (∑ i ∈ S, vI b m i j + 1) ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨i0, hi0, hmin⟩ : ∃ i0 ∈ S, ∀ j ∈ S, i0 ≤ j :=
    ⟨S.min' hS, S.min'_mem hS, fun j hj => S.min'_le j hj⟩
  have hb0 : 0 ≤ b := by linarith
  have hD : ∀ j, 0 < ∑ i ∈ S, vI b m i j + 1 := by
    intro j
    have := Finset.sum_nonneg (fun i (_ : i ∈ S) => vI_nonneg b hb0 m i j)
    linarith
  rw [← Finset.add_sum_erase S _ hi0]
  have t1 : b ^ (m - i0.val) / (∑ i ∈ S, vI b m i i0 + 1) ≤ 1 := by
    rw [div_le_one (hD i0)]
    have := Finset.single_le_sum (f := fun i => vI b m i i0)
      (fun i _ => vI_nonneg b hb0 m i i0) hi0
    rw [vI_diag] at this
    linarith
  have t_le : ∀ j ∈ S.erase i0, b ^ (m - j.val) / (∑ i ∈ S, vI b m i j + 1) ≤ 1 / b := by
    intro j hj
    have hjS := Finset.mem_of_mem_erase hj
    have hne := Finset.ne_of_mem_erase hj
    have hlt : i0 < j := lt_of_le_of_ne (hmin j hjS) (Ne.symm hne)
    rw [div_le_div_iff₀ (hD j) (by linarith)]
    have h1 : b ^ (m - j.val) * b ≤ b ^ (m - i0.val) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hb1 (by have := Fin.lt_def.mp hlt; have := j.isLt; omega)
    have h2 : b ^ (m - i0.val) ≤ ∑ i ∈ S, vI b m i j := by
      have := Finset.single_le_sum (f := fun i => vI b m i j)
        (fun i _ => vI_nonneg b hb0 m i j) hi0
      have hv : vI b m i0 j = b ^ (m - i0.val) := by simp [vI, hlt.le]
      rw [hv] at this
      exact this
    linarith
  have hsum := Finset.sum_le_card_nsmul (S.erase i0) _ (1 / b) t_le
  rw [nsmul_eq_mul] at hsum
  have hc : ((S.erase i0).card : ℝ) ≤ b := by
    rw [Finset.card_erase_of_mem hi0]
    have hcm : S.card ≤ m := by simpa using Finset.card_le_univ S
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS
    rw [Nat.cast_sub h1]
    have : (S.card : ℝ) ≤ m := by exact_mod_cast hcm
    push_cast
    linarith
  have h3 : ((S.erase i0).card : ℝ) * (1 / b) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]
    exact hc
  linarith

lemma bStar_ge (m : ℕ) (hm : 2 ≤ m) : 1 ≤ bStar m := by
  unfold bStar
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

lemma aStar_ge (m : ℕ) (hm : 2 ≤ m) : (m : ℝ) ≤ aStar m ∧ 1 ≤ aStar m := by
  unfold aStar
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 1 ≤ ((m : ℝ) - 1) ^ m := one_le_pow₀ (by linarith)
  constructor <;> nlinarith

lemma mmnl_le (m : ℕ) (hm : 2 ≤ m) :
    CustAssort.Value.zMMNL (thetaI (aStar m) m) (vI (bStar m) m) (revI (aStar m) m) m ≤
      3 * alpha (aStar m) m := by
  obtain ⟨hma, ha1⟩ := aStar_ge m hm
  have hb1 := bStar_ge m hm
  have hα := alpha_pos (aStar m) (by linarith) m (by omega)
  unfold CustAssort.Value.zMMNL
  apply Finset.sup'_le
  intro S _
  calc ∑ j : Fin m, thetaI (aStar m) m j * rev (vI (bStar m) m) (revI (aStar m) m) j S
      ≤ ∑ j : Fin m, (alpha (aStar m) m / aStar m + alpha (aStar m) m *
          (if j ∈ S then bStar m ^ (m - j.val) / (∑ i ∈ S, vI (bStar m) m i j + 1)
            else 0)) :=
        Finset.sum_le_sum (fun j _ => rev_le _ _ m ha1 (by linarith) hα.le S j)
    _ = (m : ℝ) * (alpha (aStar m) m / aStar m) + alpha (aStar m) m *
          ∑ j ∈ S, bStar m ^ (m - j.val) / (∑ i ∈ S, vI (bStar m) m i j + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
        simp
    _ ≤ 3 * alpha (aStar m) m := by
        have h1 : (m : ℝ) * (alpha (aStar m) m / aStar m) ≤ alpha (aStar m) m := by
          rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
          calc (m : ℝ) * alpha (aStar m) m = alpha (aStar m) m * m := by ring
            _ ≤ alpha (aStar m) m * aStar m := mul_le_mul_of_nonneg_left hma hα.le
        have h2 := mul_le_mul_of_nonneg_left
          (diag_le m (bStar m) hb1 (by unfold bStar; exact le_refl _) S) hα.le
        linarith

end Round3Cust

open CustAssort.Value in
theorem solution (m : ℕ) (hm : 2 ≤ m) :
    (∀ S : Finset (Fin m),
      (∑ j : Fin m, thetaI (aStar m) m j *
        CustAssort.AugGreedy.rev (vI (bStar m) m) (revI (aStar m) m) j S) ≤
        3 * alpha (aStar m) m) ∧
      zMMNL (thetaI (aStar m) m) (vI (bStar m) m)
        (revI (aStar m) m) m ≤ 3 * alpha (aStar m) m := by
  have h := Round3Cust.mmnl_le m hm
  refine ⟨?_, h⟩
  intro S
  have hmem : S ∈ feasible m m := Finset.mem_filter.mpr
    ⟨Finset.mem_univ S, by simpa using Finset.card_le_univ S⟩
  exact (Finset.le_sup' (s := feasible m m)
    (fun B : Finset (Fin m) => ∑ j : Fin m, thetaI (aStar m) m j *
      CustAssort.AugGreedy.rev (vI (bStar m) m) (revI (aStar m) m) j B) hmem).trans h
