-- Prove2me | solution 1 for MindUpload.StratumShift.exactCompositionMargin
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T03:16:30.641692+00:00
-- url     : https://prove2.me/submissions/41f1ad6c-0411-42f3-8ef4-b07c5d1feb92

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
namespace MindUpload.StratumShift

theorem exactCompositionMargin
    {I : Type*} [Fintype I] (p q d : I → ℝ) (l u r : ℝ)
    (hlu : l < u) (hb : ∀ i : I, l ≤ d i ∧ d i ≤ u)
    (hm : (∑ i, q i) = (∑ i, p i))
    (ht : (∑ i, max (q i - p i) 0) ≤ r) :
    let base := ∑ i, p i * d i
    let alt := ∑ i, q i * d i
    base - r * (u-l) ≤ alt ∧
      (alt = base - r * (u-l) ↔
        (∑ i, max (q i - p i) 0) = r ∧
        ∀ i : I, (p i < q i → d i = l) ∧ (q i < p i → d i = u)) := by
  intro base alt
  have snn : ∀ f : I → ℝ, (∀ i, 0 ≤ f i) → ∀ s : Finset I, 0 ≤ ∑ i ∈ s, f i := by
    intro f hf s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have := hf a
      grind
  have sz : ∀ f : I → ℝ, (∀ i, 0 ≤ f i) → ∑ i, f i = 0 → ∀ i, f i = 0 := by
    intro f hf h0 i
    classical
    have e := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
    have := snn f hf (Finset.univ.erase i)
    have := hf i
    grind
  set P : I → ℝ := fun i => max (q i - p i) 0 with hPdef
  set N : I → ℝ := fun i => max (p i - q i) 0 with hNdef
  have hPN : ∀ i, q i - p i = P i - N i := by
    intro i
    simp only [P, N, max_def]
    split_ifs <;> grind
  have hP0 : ∀ i, 0 ≤ P i := fun i => le_max_right _ _
  have hN0 : ∀ i, 0 ≤ N i := fun i => le_max_right _ _
  have hsum : ∑ i, P i = ∑ i, N i := by
    have h0 : ∑ i, (q i - p i) = 0 := by rw [Finset.sum_sub_distrib, hm]; grind
    have h1 : ∑ i, (P i - N i) = 0 := by
      rw [← h0]; exact Finset.sum_congr rfl (fun i _ => (hPN i).symm)
    rw [Finset.sum_sub_distrib] at h1
    grind
  have e1 : alt - base = ∑ i, (P i - N i) * d i := by
    simp only [alt, base]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hPN i]; grind
  have e2 : ∑ i, P i * (d i - l) + ∑ i, N i * (u - d i)
      = ∑ i, (P i - N i) * d i + (u - l) * ∑ i, P i := by
    rw [← Finset.sum_add_distrib]
    have h : ∀ i, P i * (d i - l) + N i * (u - d i) = (P i - N i) * d i + (u * N i - l * P i) := by
      intro i; grind
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← hsum]
    grind
  have S1 : 0 ≤ ∑ i, P i * (d i - l) :=
    snn _ (fun i => mul_nonneg (hP0 i) (sub_nonneg.2 (hb i).1)) _
  have S2 : 0 ≤ ∑ i, N i * (u - d i) :=
    snn _ (fun i => mul_nonneg (hN0 i) (sub_nonneg.2 (hb i).2)) _
  have hT : ∑ i, max (q i - p i) 0 = ∑ i, P i := rfl
  have S3 : 0 ≤ (r - ∑ i, P i) * (u - l) :=
    mul_nonneg (sub_nonneg.2 (hT ▸ ht)) (sub_nonneg.2 hlu.le)
  have key : alt - base + r * (u - l) =
      ∑ i, P i * (d i - l) + ∑ i, N i * (u - d i) + (r - ∑ i, P i) * (u - l) := by
    rw [e2, e1]; grind
  refine ⟨by grind, ?_⟩
  rw [hT]
  constructor
  · intro heq
    have hz : ∑ i, P i * (d i - l) + ∑ i, N i * (u - d i) + (r - ∑ i, P i) * (u - l) = 0 := by
      rw [← key]; grind
    have z1 : ∑ i, P i * (d i - l) = 0 := by grind
    have z2 : ∑ i, N i * (u - d i) = 0 := by grind
    have z3 : (r - ∑ i, P i) * (u - l) = 0 := by grind
    have hul : u - l ≠ 0 := by grind
    rcases mul_eq_zero.1 z3 with h3 | h3
    · refine ⟨by grind, fun i => ⟨fun hpq => ?_, fun hqp => ?_⟩⟩
      · have := sz _ (fun i => mul_nonneg (hP0 i) (sub_nonneg.2 (hb i).1)) z1 i
        have hPi : 0 < P i := lt_max_of_lt_left (by grind)
        rcases mul_eq_zero.1 this with h | h
        · grind
        · grind
      · have := sz _ (fun i => mul_nonneg (hN0 i) (sub_nonneg.2 (hb i).2)) z2 i
        have hNi : 0 < N i := lt_max_of_lt_left (by grind)
        rcases mul_eq_zero.1 this with h | h
        · grind
        · grind
    · exact absurd h3 hul
  · rintro ⟨hTr, hcond⟩
    have z1 : ∑ i, P i * (d i - l) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rcases lt_or_ge (p i) (q i) with h | h
      · rw [(hcond i).1 h]; grind
      · have : P i = 0 := max_eq_right (by grind)
        rw [this]; grind
    have z2 : ∑ i, N i * (u - d i) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rcases lt_or_ge (q i) (p i) with h | h
      · rw [(hcond i).2 h]; grind
      · have : N i = 0 := max_eq_right (by grind)
        rw [this]; grind
    have : (r - ∑ i, P i) * (u - l) = 0 := by rw [hTr]; grind
    grind

end MindUpload.StratumShift

open MindUpload.StratumShift in
theorem solution
    {I : Type*} [Fintype I] (p q d : I → ℝ) (l u r : ℝ)
    (hlu : l < u) (hb : ∀ i : I, l ≤ d i ∧ d i ≤ u)
    (hm : (∑ i, q i) = (∑ i, p i))
    (ht : (∑ i, max (q i - p i) 0) ≤ r) :
    let base := ∑ i, p i * d i
    let alt := ∑ i, q i * d i
    base - r * (u-l) ≤ alt ∧
      (alt = base - r * (u-l) ↔
        (∑ i, max (q i - p i) 0) = r ∧
        ∀ i : I, (p i < q i → d i = l) ∧ (q i < p i → d i = u)) :=
  MindUpload.StratumShift.exactCompositionMargin p q d l u r hlu hb hm ht
