-- Prove2me | solution 1 for PrimeGap186.kloosterman2_correlation_mean_square
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:09:29.68759+00:00
-- url     : https://prove2.me/submissions/af7e4c1a-7a71-4919-b17f-b69353b62251

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_ea.hex_ad.Thm_PrimeGap186_kloosterman2_second_moment
namespace PrimeGap186
variable (p : ℕ) [Fact p.Prime]
theorem kloosterman2_shifted_energy (A b : ZMod p) (hA : A ≠ 0) :
    ∑ t : ZMod p, ‖unnormalizedKloosterman2 p (A / (t+b))‖ ^ 2 =
      (p : ℝ) * (p - 1 : ℝ) := by
  rw [← kloosterman2_second_moment]
  let e := ((Equiv.addRight b).trans (Equiv.inv (ZMod p))).trans (Equiv.mulLeft₀ A hA)
  simp only [div_eq_mul_inv]
  exact e.sum_comp (fun c => ‖unnormalizedKloosterman2 p c‖ ^ 2)
end PrimeGap186
open scoped ComplexConjugate
namespace PrimeGap186
variable {p : ℕ} [Fact p.Prime]
private theorem freq_orth (u v : ZMod p) (a b : ℂ) :
    (∑ c : ZMod p, (ZMod.stdAddChar (c / u) * a) *
      conj (ZMod.stdAddChar (c / v) * b)) =
    if u = v then (p : ℂ) * (a * conj b) else 0 := by
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  calc
    _ = ∑ c : ZMod p, ψ (c * (u⁻¹ - v⁻¹)) * (a * conj b) := by
      apply Finset.sum_congr rfl
      intro c _
      dsimp [ψ]
      rw [map_mul, ← AddChar.map_neg_eq_conj, mul_mul_mul_comm,
        ← AddChar.map_add_eq_mul]
      simp only [div_eq_mul_inv, mul_add, mul_neg, sub_eq_add_neg]
    _ = _ := by
      rw [← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
      by_cases h : u = v
      · subst v
        simp only [sub_self, if_true, ZMod.card]
      · have hi : u⁻¹ - v⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne h)
        rw [if_neg hi, if_neg h, Nat.cast_zero, zero_mul]

private theorem energy_transform (f : ZMod p → ℂ) :
    ∑ c : ZMod p, ‖∑ u : ZMod p, ZMod.stdAddChar (c / u) * f u‖ ^ 2 =
      (p : ℝ) * ∑ u, ‖f u‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  simp_rw [freq_orth]
  simp [Complex.mul_conj]

private theorem K_reindex (t A : ZMod p) (ht : t ≠ 0) :
    unnormalizedKloosterman2 p (A / t) =
      ∑ x : ZMod p, if x ≠ 0 then
        ZMod.stdAddChar (A / x) * ZMod.stdAddChar (x / t) else 0 := by
  rw [← Finset.sum_filter]
  unfold unnormalizedKloosterman2
  refine Finset.sum_bij (fun u _ => t * (u : ZMod p)) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero ht u.ne_zero⟩
  · intro u _ v _ h
    exact Units.ext (mul_left_cancel₀ ht h)
  · intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    exact ⟨Units.mk0 (x/t) (div_ne_zero hn ht), Finset.mem_univ _, mul_div_cancel₀ x ht⟩
  · intro u _
    rw [← AddChar.map_add_eq_mul, mul_div_cancel_left₀ _ ht, add_comm]
    congr 1
    field_simp

private theorem double_energy (f : ZMod p → ℂ) (h0 : f 0 = 0) :
    ∑ A : ZMod p, ‖∑ t : ZMod p, unnormalizedKloosterman2 p (A / t) * f t‖ ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ t, ‖f t‖ ^ 2 := by
  let g (x : ZMod p) := ∑ t : ZMod p, ZMod.stdAddChar (x / t) * f t
  let h (x : ZMod p) := if x ≠ 0 then g x else 0
  have eq (A : ZMod p) :
      ∑ t, unnormalizedKloosterman2 p (A / t) * f t =
        ∑ x, ZMod.stdAddChar (A / x) * h x := by
    calc
      _ = ∑ t : ZMod p, ∑ x : ZMod p, if x ≠ 0 then
            ZMod.stdAddChar (A / x) * (ZMod.stdAddChar (x / t) * f t) else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t = 0
        · simp [ht, h0]
        rw [K_reindex t A ht, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        split <;> simp [mul_assoc]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x = 0 <;> simp [h, g, hx, Finset.mul_sum]
  simp_rw [eq]
  rw [energy_transform, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
  rw [← energy_transform f]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x = 0
  · simp only [hx, h, ne_eq, not_true_eq_false, if_false, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · simp only [h, if_pos hx, g, le_refl]

end PrimeGap186
open PrimeGap186
theorem solution (p : ℕ) [Fact p.Prime] (B : ZMod p) (hB : B ≠ 0) :
    ∑ A : ZMod p, ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ^ 2 ≤
        (p : ℝ) ^ 3 * (p - 1 : ℝ) := by
  let f (t : ZMod p) := if t ≠ 0 ∧ t ≠ -1 then
    unnormalizedKloosterman2 p (B / (t+1)) else 0
  have hf : ∑ t, ‖f t‖ ^ 2 ≤ (p : ℝ) * (p - 1 : ℝ) := by
    rw [← kloosterman2_shifted_energy p B 1 hB]
    apply Finset.sum_le_sum
    intro t _
    dsimp only [f]
    split
    · exact le_rfl
    · simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
  have e := double_energy f (by simp [f])
  have b := e.trans (mul_le_mul_of_nonneg_left hf (sq_nonneg _))
  rw [← mul_assoc, ← pow_succ] at b
  simpa only [f, mul_ite, mul_zero] using b
