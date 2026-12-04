-- Prove2me | solution 1 for ProdMixedTomo.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T05:37:59.763753+00:00
-- url     : https://prove2.me/submissions/b20f5ee0-b442-435a-b19b-3d9a664a9faf

import Mathlib
import Definitions.hex_51.hex_86.Def_ProdMixedTomo_BinaryProduct
import Definitions.hex_5e.hex_e4.Def_ProdMixedTomo_TestNorms

open ProdMixedTomo

theorem solution (n : ℕ) (μ ν : Fin n → ℝ) (hμ : μ ∈ MeanBox n) (hν : ν ∈ MeanBox n) :
    (∀ y ∈ Tset ν, (Real.sqrt (1 + vnorm ν (ν - μ)))⁻¹ • y ∈ Tset μ) ∧
    (∀ M ∈ TTset ν, (1 + vnorm ν (ν - μ))⁻¹ • M ∈ TTset μ) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = vnorm ν (ν - μ) := ⟨_, rfl⟩
  rw [← hs]
  have hbdd : BddAbove ((fun y => y ⬝ᵥ (ν - μ)) '' Tset ν) := by
    refine ⟨∑ i, |(ν - μ) i|, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    show ∑ i, y i * (ν - μ) i ≤ _
    apply Finset.sum_le_sum
    intro i _
    calc y i * (ν - μ) i ≤ |y i * (ν - μ) i| := le_abs_self _
      _ = |y i| * |(ν - μ) i| := abs_mul _ _
      _ ≤ 1 * |(ν - μ) i| := mul_le_mul_of_nonneg_right (hy.1 i) (abs_nonneg _)
      _ = |(ν - μ) i| := one_mul _
  have hsdef : s = sSup ((fun y => y ⬝ᵥ (ν - μ)) '' Tset ν) := hs
  have key : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) → ∑ i, ν i * z i ≤ 1 →
      ∑ i, μ i * z i ≤ 1 + s := by
    intro z hz hsum
    have hmem : (fun i => -z i) ∈ Tset ν := by
      refine ⟨fun i => ?_, ?_⟩
      · show |-z i| ≤ 1
        rw [abs_neg, abs_of_nonneg (hz i).1]
        exact (hz i).2
      · show ∑ i, ν i * (-z i) ^ 2 ≤ 1
        refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hsum
        have h1 := mul_nonneg (hν i).1 (mul_nonneg (hz i).1 (sub_nonneg.mpr (hz i).2))
        linarith
    have hle : (fun i => -z i) ⬝ᵥ (ν - μ) ≤ sSup ((fun y => y ⬝ᵥ (ν - μ)) '' Tset ν) :=
      le_csSup hbdd ⟨_, hmem, rfl⟩
    have e : (fun i => -z i) ⬝ᵥ (ν - μ) = ∑ i, μ i * z i - ∑ i, ν i * z i := by
      show ∑ i, (-z i) * (ν - μ) i = _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      ring
    rw [e, ← hsdef] at hle
    linarith
  have hs0 : 0 ≤ s := by
    have h0mem : (0 : Fin n → ℝ) ∈ Tset ν := ⟨fun i => by simp, by simp⟩
    have hle : (0 : Fin n → ℝ) ⬝ᵥ (ν - μ) ≤ sSup ((fun y => y ⬝ᵥ (ν - μ)) '' Tset ν) :=
      le_csSup hbdd ⟨0, h0mem, rfl⟩
    rw [zero_dotProduct, ← hsdef] at hle
    exact hle
  have h1s : 0 < 1 + s := by linarith
  constructor
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hk := key (fun i => y i ^ 2)
      (fun i => ⟨sq_nonneg _, by
        have h := abs_le.mp (hy1 i)
        nlinarith [h.1, h.2]⟩) hy2
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Real.sqrt (1 + s))⁻¹ := ⟨_, rfl⟩
    rw [← hc]
    have hsq : 1 ≤ Real.sqrt (1 + s) := by
      rw [Real.one_le_sqrt]
      linarith
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    have hc1 : c ≤ 1 := by rw [hc]; exact inv_le_one_of_one_le₀ hsq
    have hc2 : c ^ 2 = (1 + s)⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt h1s.le]
    refine ⟨fun i => ?_, ?_⟩
    · show |c * y i| ≤ 1
      rw [abs_mul, abs_of_nonneg hc0]
      calc c * |y i| ≤ 1 * 1 := mul_le_mul hc1 (hy1 i) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · show ∑ i, μ i * (c * y i) ^ 2 ≤ 1
      have e : ∑ i, μ i * (c * y i) ^ 2 = (1 + s)⁻¹ * ∑ i, μ i * y i ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_pow, hc2]
        ring
      rw [e, inv_mul_le_iff₀ h1s]
      linarith
  · intro M hM
    obtain ⟨hM1, hM2, hM3⟩ := hM
    have hd : ∀ i, 0 ≤ M i i := fun i => hM1.diag_nonneg
    have hk := key (fun i => M i i) (fun i => ⟨hd i, hM2 i⟩) hM3
    have hinv0 : 0 ≤ (1 + s)⁻¹ := by positivity
    have hinv1 : (1 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨hM1.smul hinv0, fun i => ?_, ?_⟩
    · show (1 + s)⁻¹ * M i i ≤ 1
      calc (1 + s)⁻¹ * M i i ≤ 1 * 1 := mul_le_mul hinv1 (hM2 i) (hd i) zero_le_one
        _ = 1 := one_mul 1
    · show ∑ i, μ i * ((1 + s)⁻¹ * M i i) ≤ 1
      have e : ∑ i, μ i * ((1 + s)⁻¹ * M i i) = (1 + s)⁻¹ * ∑ i, μ i * M i i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [e, inv_mul_le_iff₀ h1s]
      linarith
