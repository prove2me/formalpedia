-- Prove2me | solution 1 for ChoresWMMS.wmms_relaxes_prop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:41:12.570381+00:00
-- url     : https://prove2.me/submissions/63e4f6fd-88d6-4d05-b483-d58b06cfbb21

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace RP

open Finset

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem sum_bundles (I : Instance N M) (i : N) (A : M → N) :
    ∑ j, I.cost i (bundle A j) = I.cost i univ := by
  unfold Instance.cost bundle
  exact Finset.sum_fiberwise univ A (fun e => I.v i e)

theorem wmms_ge_avg (I : Instance N M) (hw : ∀ j, 0 < I.w j) (i : N) :
    I.w i * (I.cost i univ / ∑ l, I.w l) ≤ WMMS I i := by
  unfold WMMS
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  apply Finset.le_inf'
  intro A _
  have hW : 0 < ∑ l, I.w l := Finset.sum_pos (fun l _ => hw l) univ_nonempty
  rw [div_le_iff₀ hW, ← sum_bundles I i A, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have := Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (Finset.mem_univ j)
  rw [div_le_iff₀ (hw j)] at this
  exact this
theorem unfairness_scale (I J : Instance N M) (i : N) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hw : ∀ j, J.w j = a * I.w j) (hv : ∀ e, J.v i e = b * I.v i e) (A : M → N) :
    unfairness J i A = (b / a) * unfairness I i A := by
  unfold unfairness
  have hmono : Monotone (fun x : ℝ => (b / a) * x) :=
    fun x y hxy => mul_le_mul_of_nonneg_left hxy (div_nonneg hb ha.le)
  rw [Finset.apply_sup'_eq_sup'_comp _ _ (fun x y => Monotone.map_sup hmono x y)]
  congr 1; ext j
  simp only [Function.comp, Instance.cost, hv, hw, ← Finset.mul_sum]
  field_simp

theorem wmms_scale (I J : Instance N M) (i : N) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hw : ∀ j, J.w j = a * I.w j) (hv : ∀ e, J.v i e = b * I.v i e) :
    WMMS J i = b * WMMS I i := by
  unfold WMMS
  simp only [unfairness_scale I J i a b ha hb hw hv]
  have hmono : Monotone (fun x : ℝ => (b / a) * x) :=
    fun x y hxy => mul_le_mul_of_nonneg_left hxy (div_nonneg hb ha.le)
  rw [show (fun A : M → N => b / a * unfairness I i A) = (fun x => b / a * x) ∘
    (fun A => unfairness I i A) from rfl,
    ← Finset.apply_inf'_eq_inf'_comp _ _ (fun x y => Monotone.map_inf hmono x y), hw i]
  field_simp



end RP
end ChoresWMMS

open ChoresWMMS ChoresWMMS.RP Finset in
theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) :
    (I.Normalized → ∀ i, I.w i * I.cost i univ ≤ WMMS I i) ∧
    (I.Normalized → ∀ A : M → N,
      (∀ i, I.cost i (bundle A i) ≤ I.w i * I.cost i univ) → IsApproxWMMS I 1 A) ∧
    (I.Normalized → 2 ≤ Fintype.card N → Fintype.card M = 1 → (∀ i e, 0 < I.v i e) →
      ∀ A : M → N, ¬ ∀ i, I.cost i (bundle A i) ≤ I.w i * I.cost i univ) ∧
    (∀ c : ℝ, 0 < c → ∀ i, WMMS (⟨fun j => c * I.w j, I.v⟩ : Instance N M) i = WMMS I i) := by
  have hge : I.Normalized → ∀ i, I.w i * I.cost i univ ≤ WMMS I i := by
    intro hn i
    have := wmms_ge_avg I hI.1 i
    rw [show ∑ l, I.w l = 1 from hn, div_one] at this
    exact this
  refine ⟨hge, ?_, ?_, ?_⟩
  · intro hn A hA i
    rw [one_mul]
    exact le_trans (hA i) (hge hn i)
  · intro hn hN hM hpos A hA
    obtain ⟨e, he⟩ := Fintype.card_eq_one_iff.mp hM
    set a := A e
    have huniv : (univ : Finset M) = {e} := by
      ext x; simp [he x]
    have hb : bundle A a = univ := by
      ext x; simp [bundle, he x, a]
    have h := hA a
    rw [hb] at h
    have hc : 0 < I.cost a univ := by
      rw [huniv]; unfold Instance.cost; simp [hpos a e]
    -- w_a < 1 since another agent has positive weight
    have hwa : I.w a < 1 := by
      obtain ⟨b, hb'⟩ : ∃ b, b ≠ a := by
        by_contra hcon
        push Not at hcon
        have : Fintype.card N ≤ 1 := Fintype.card_le_one_iff.mpr (fun x y => by
          rw [hcon x, hcon y])
        omega
      have hsum : I.w a + I.w b ≤ ∑ l, I.w l := by
        rw [← Finset.sum_pair hb'.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun j _ _ => (hI.1 j).le)
      rw [show ∑ l, I.w l = 1 from hn] at hsum
      linarith [hI.1 b]
    nlinarith
  · intro c hc i
    exact (wmms_scale I ⟨fun j => c * I.w j, I.v⟩ i c 1 hc zero_le_one (fun j => rfl)
      (fun e => by simp)).trans (one_mul _)
