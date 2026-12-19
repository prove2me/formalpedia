-- Prove2me | solution 1 for PrimeGap186.kloosterman3_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:17:39.40309+00:00
-- url     : https://prove2.me/submissions/e177ab7b-c63f-4b03-8326-3baa761e959e

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_ea.hex_ad.Thm_PrimeGap186_kloosterman2_second_moment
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
private theorem char_zero_sum :
    ∑ w : ZMod p, ZMod.stdAddChar w = 0 := by
  simpa using AddChar.sum_mulShift (1 : ZMod p) (ZMod.isPrimitive_stdAddChar p)

private theorem expandK (t : ZMod p) :
    unnormalizedKloosterman2 p t =
      ∑ u : ZMod p, if u ≠ 0 then ZMod.stdAddChar (u + t/u) else 0 := by
  rw [← Finset.sum_filter]
  unfold unnormalizedKloosterman2
  refine Finset.sum_bij (fun u _ => (u : ZMod p)) ?_ ?_ ?_ ?_
  · exact fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero⟩
  · exact fun _ _ _ _ h => Units.ext h
  · intro x hx
    exact ⟨Units.mk0 x (Finset.mem_filter.mp hx).2, Finset.mem_univ _, rfl⟩
  · intros; rfl

private theorem kzero : unnormalizedKloosterman2 p 0 = -1 := by
  rw [expandK]
  have h : (∑ u : ZMod p, if u ≠ 0 then ZMod.stdAddChar (u + 0/u) else 0) +
      (∑ u : ZMod p, if u = 0 then (1 : ℂ) else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Eq.trans _ (char_zero_sum (p := p))
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u = 0 <;> simp [hu]
  simpa using (eq_neg_of_add_eq_zero_left h)

private theorem triple_row (u v c : ZMod p) :
    (∑ w : ZMod p, if u*v*w = c then ZMod.stdAddChar (u+v+w) else 0) =
    if u*v ≠ 0 then ZMod.stdAddChar (c/(u*v)) * ZMod.stdAddChar (u+v) else 0 := by
  by_cases h : u*v = 0
  · by_cases hc : c = 0
    · simp [h, hc, AddChar.map_add_eq_mul, ← Finset.mul_sum, char_zero_sum]
    · simp [h, Ne.symm hc]
  simp_rw [mul_comm (u*v) _, ← eq_div_iff h]
  rw [if_pos h]
  simp [AddChar.map_add_eq_mul, mul_comm]

private theorem rank3_transform (c : ZMod p) :
    normalizedKloosterman3 p c = (p : ℂ)⁻¹ *
    ∑ t : ZMod p, ZMod.stdAddChar (c/t) *
      (if t ≠ 0 then unnormalizedKloosterman2 p t else 0) := by
  unfold normalizedKloosterman3
  congr 1
  have mask (t : ZMod p) : (if t ≠ 0 then unnormalizedKloosterman2 p t else 0) =
      ∑ u : ZMod p, if t ≠ 0 then (if u ≠ 0 then ZMod.stdAddChar (u + t/u) else 0) else 0 := by
    by_cases h : t = 0 <;> simp [h, expandK]
  simp_rw [triple_row, mask, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun t u => ZMod.stdAddChar (c/t) *
    (if t ≠ 0 then (if u ≠ 0 then ZMod.stdAddChar (u + t/u) else 0) else 0))]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u = 0
  · simp [hu]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ ?_
  intro v
  simp only [Equiv.mulLeft₀_apply, if_pos hu, mul_div_cancel_left₀ _ hu, mul_ite, mul_zero]

end PrimeGap186
open PrimeGap186
theorem solution (p : ℕ) [Fact p.Prime] :
    (p : ℝ) * (∑ c : ZMod p, ‖normalizedKloosterman3 p c‖ ^ 2) =
      (p : ℝ) * (p - 1 : ℝ) - 1 := by
  let f (t : ZMod p) := if t ≠ 0 then unnormalizedKloosterman2 p t else 0
  have hf : (∑ t, ‖f t‖ ^ 2) = (p : ℝ) * (p - 1 : ℝ) - 1 := by
    rw [eq_sub_iff_add_eq, ← kloosterman2_second_moment]
    have h : (1 : ℝ) = ∑ t : ZMod p, if t = 0 then (1 : ℝ) else 0 := by simp
    rw [h, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = 0 <;> simp [f, ht, kzero]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have e := energy_transform f
  rw [hf] at e
  simp_rw [rank3_transform, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  rw [← Finset.mul_sum]
  dsimp only [f] at e
  rw [e]
  field_simp
