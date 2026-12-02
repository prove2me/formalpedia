-- Prove2me | solution 1 for SetMultCost.fact_5_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:36:55.091571+00:00
-- url     : https://prove2.me/submissions/ffa8f0ec-9efd-4145-8dcb-bd55fb4137ef

import Mathlib
import Definitions.hex_09.hex_66.Def_SetMultCost_cfDen

section
namespace SetMultCost
namespace Dev.F52

theorem den_mono (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    ∀ k, 1 ≤ cfDen a k ∧ cfDen a k ≤ cfDen a (k + 1) := by
  intro k
  induction k with
  | zero => have := ha 1 le_rfl; simp [cfDen]; omega
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := ha (k + 2) (by omega)
    refine ⟨by omega, ?_⟩
    show cfDen a (k+1) ≤ a (k+2) * cfDen a (k+1) + cfDen a k
    nlinarith

theorem det (a : ℕ → ℤ) (k : ℕ) :
    cfNum a (k + 1) * cfDen a k - cfNum a k * cfDen a (k + 1) = (-1) ^ k := by
  induction k with
  | zero => simp [cfNum, cfDen]
  | succ k ih =>
    show (a (k+2) * cfNum a (k + 1) + cfNum a k) * cfDen a (k+1) -
      cfNum a (k+1) * (a (k+2) * cfDen a (k + 1) + cfDen a k) = (-1) ^ (k+1)
    rw [pow_succ]; linarith

theorem det2 (a : ℕ → ℤ) (k : ℕ) :
    cfNum a (k + 2) * cfDen a k - cfNum a k * cfDen a (k + 2) = (-1) ^ k * a (k + 2) := by
  have := det a k
  show (a (k+2) * cfNum a (k + 1) + cfNum a k) * cfDen a k -
      cfNum a k * (a (k+2) * cfDen a (k + 1) + cfDen a k) = _
  linear_combination (a (k+2)) * this

theorem E_rec (a : ℕ → ℤ) (α : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k) =
      a (k + 2) * ((-1 : ℝ) ^ (k + 1) * ((cfDen a (k + 1) : ℝ) * α - cfNum a (k + 1))) +
      (-1 : ℝ) ^ (k + 2) * ((cfDen a (k + 2) : ℝ) * α - cfNum a (k + 2)) := by
  have h1 : cfDen a (k+2) = a (k+2) * cfDen a (k+1) + cfDen a k := rfl
  have h2 : cfNum a (k+2) = a (k+2) * cfNum a (k+1) + cfNum a k := rfl
  rw [h1, h2]; push_cast
  ring

theorem ratio (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (k : ℕ) :
    (cfNum a (k + 2) : ℝ) / cfDen a (k + 2) - (cfNum a k : ℝ) / cfDen a k =
      (-1 : ℝ) ^ k * a (k + 2) / ((cfDen a k : ℝ) * cfDen a (k + 2)) := by
  have h0 : (0 : ℝ) < cfDen a k := by exact_mod_cast (den_mono a ha k).1
  have h2 : (0 : ℝ) < cfDen a (k+2) := by exact_mod_cast (den_mono a ha (k+2)).1
  have := congrArg (fun x : ℤ => (x : ℝ)) (det2 a k)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at this
  field_simp
  linarith

theorem E_pos (a : ℕ → ℤ) (α : ℝ) (h : IsCFValue a α) (k : ℕ) :
    0 < (-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k) := by
  obtain ⟨ha, hl⟩ := h
  have hq : ∀ n, (0 : ℝ) < cfDen a n := fun n => by exact_mod_cast (den_mono a ha n).1
  have hap : ∀ n, (1 : ℝ) ≤ a (n+2) := fun n => by exact_mod_cast ha (n+2) (by omega)
  have key : ∀ j, (cfNum a (2*j) : ℝ) / cfDen a (2*j) < (cfNum a (2*(j+1)) : ℝ) / cfDen a (2*(j+1)) := by
    intro j
    have := ratio a ha (2*j)
    have e : 2*(j+1) = 2*j+2 := by ring
    rw [e]
    have h3 : (0:ℝ) < (-1 : ℝ) ^ (2*j) * a (2*j + 2) / ((cfDen a (2*j) : ℝ) * cfDen a (2*j + 2)) := by
      rw [Even.neg_one_pow (by simp)]
      have := hq (2*j); have := hq (2*j+2); have := hap (2*j)
      positivity
    linarith
  have key' : ∀ j, (cfNum a (2*j+1+2) : ℝ) / cfDen a (2*j+1+2) < (cfNum a (2*j+1) : ℝ) / cfDen a (2*j+1) := by
    intro j
    have := ratio a ha (2*j+1)
    have h3 : (-1 : ℝ) ^ (2*j+1) * a (2*j+1 + 2) / ((cfDen a (2*j+1) : ℝ) * cfDen a (2*j+1 + 2)) < 0 := by
      rw [Odd.neg_one_pow (by simp)]
      have := hq (2*j+1); have := hq (2*j+1+2); have := hap (2*j+1)
      rw [neg_one_mul, neg_div]
      rw [neg_lt_zero]; positivity
    linarith
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hm : Monotone (fun j => (cfNum a (2*j) : ℝ) / cfDen a (2*j)) :=
      monotone_nat_of_le_succ (fun j => (key j).le)
    have ht : Filter.Tendsto (fun j => (cfNum a (2*j) : ℝ) / cfDen a (2*j)) Filter.atTop (nhds α) :=
      hl.comp (Filter.tendsto_atTop_mono (fun j => (by omega : j ≤ 2*j)) Filter.tendsto_id)
    have h1 := hm.ge_of_tendsto ht (j+1)
    have h2 := key j
    have : (cfNum a (2*j) : ℝ) / cfDen a (2*j) < α := lt_of_lt_of_le h2 h1
    rw [div_lt_iff₀ (hq _)] at this
    rw [Even.neg_one_pow (by simp)]; linarith
  · have hm : Antitone (fun j => (cfNum a (2*j+1) : ℝ) / cfDen a (2*j+1)) :=
      antitone_nat_of_succ_le (fun j => by
        have := key' j
        have e : 2*(j+1)+1 = 2*j+1+2 := by ring
        simp only [e]; exact this.le)
    have ht : Filter.Tendsto (fun j => (cfNum a (2*j+1) : ℝ) / cfDen a (2*j+1)) Filter.atTop (nhds α) :=
      hl.comp (Filter.tendsto_atTop_mono (fun j => (by omega : j ≤ 2*j+1)) Filter.tendsto_id)
    have h1 := hm.le_of_tendsto ht (j+1)
    have h2 := key' j
    have e : 2*(j+1)+1 = 2*j+1+2 := by ring
    have h1' : α ≤ (cfNum a (2*j+1+2) : ℝ) / cfDen a (2*j+1+2) := by
      simpa only [e] using h1
    have : α < (cfNum a (2*j+1) : ℝ) / cfDen a (2*j+1) := lt_of_le_of_lt h1' h2
    rw [lt_div_iff₀ (hq _)] at this
    rw [Odd.neg_one_pow (by simp)]; linarith

/-- E_k >= E_{k+1}, in the sharper form E_k = a E_{k+1} + E_{k+2}. -/
theorem E_dec (a : ℕ → ℤ) (α : ℝ) (h : IsCFValue a α) (k : ℕ) :
    (-1 : ℝ) ^ (k+1) * ((cfDen a (k+1) : ℝ) * α - cfNum a (k+1)) ≤
      (-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k) := by
  have h1 := E_rec a α k
  have h2 := E_pos a α h (k+1)
  have h3 := E_pos a α h (k+2)
  have hap : (1 : ℝ) ≤ a (k+2) := by exact_mod_cast h.1 (k+2) (by omega)
  nlinarith

/-- q_{k+1} E_k + q_k E_{k+1} = 1 -/
theorem E_det (a : ℕ → ℤ) (α : ℝ) (k : ℕ) :
    (cfDen a (k+1) : ℝ) * ((-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k)) +
    (cfDen a k : ℝ) * ((-1 : ℝ) ^ (k+1) * ((cfDen a (k+1) : ℝ) * α - cfNum a (k+1))) = 1 := by
  have := congrArg (fun x : ℤ => (x : ℝ)) (det a k)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at this
  have hs : ((-1:ℝ)^k) * ((-1:ℝ)^k) = 1 := by rw [← mul_pow]; simp
  rw [pow_succ]
  generalize (-1:ℝ)^k = s at *
  linear_combination s * this + hs

end Dev.F52

open Dev.F52 in
theorem chk_fact_5_2 (a : ℕ → ℤ) (α : ℝ) (h : IsCFValue a α) :
    (∀ (k : ℕ) (p q : ℤ), cfDen a k ≤ q → q < cfDen a (k + 1) →
      |(cfDen a k : ℝ) * α - (cfNum a k : ℝ)| ≤ |(q : ℝ) * α - (p : ℝ)|) ∧
    ∀ k : ℕ, 1 / ((cfDen a k : ℝ) + (cfDen a (k + 1) : ℝ)) ≤
        |(cfDen a k : ℝ) * α - (cfNum a k : ℝ)| ∧
      |(cfDen a k : ℝ) * α - (cfNum a k : ℝ)| ≤ 1 / (cfDen a (k + 1) : ℝ) := by
  have hD : ∀ k : ℕ, |(cfDen a k : ℝ) * α - (cfNum a k : ℝ)| =
      (-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k) := by
    intro k
    have hp := E_pos a α h k
    have : |(-1 : ℝ) ^ k| = 1 := by simp
    rw [← abs_of_pos hp, abs_mul, this, one_mul]
  refine ⟨?_, ?_⟩
  · intro k p q hk1 hk2
    obtain ⟨hq0, hqq⟩ := den_mono a h.1 k
    have hE0 := E_pos a α h k
    have hE1 := E_pos a α h (k+1)
    rw [hD k]
    have hdet := det a k
    have hsZ : ((-1:ℤ)^k) * ((-1:ℤ)^k) = 1 := by rw [← mul_pow]; simp
    have hsR : ((-1:ℝ)^k) * ((-1:ℝ)^k) = 1 := by rw [← mul_pow]; simp
    set ε : ℤ := (-1:ℤ)^k with hε
    set u : ℤ := ε * (q * cfNum a (k+1) - p * cfDen a (k+1)) with hu
    set v : ℤ := ε * (p * cfDen a k - q * cfNum a k) with hv
    have hqe : q = u * cfDen a k + v * cfDen a (k+1) := by
      rw [hu, hv]; linear_combination (-(q)) * hsZ + (-(ε*q)) * hdet
    have hpe : p = u * cfNum a k + v * cfNum a (k+1) := by
      rw [hu, hv]; linear_combination (-(p)) * hsZ + (-(ε*p)) * hdet
    have hεR : ((ε : ℤ) : ℝ) = (-1:ℝ)^k := by rw [hε]; push_cast; rfl
    have hDq : (-1:ℝ)^k * ((q:ℝ) * α - p) =
        (u:ℝ) * ((-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k)) -
        (v:ℝ) * ((-1 : ℝ) ^ (k+1) * ((cfDen a (k+1) : ℝ) * α - cfNum a (k+1))) := by
      have e1 : ((q:ℤ):ℝ) = (u:ℝ) * cfDen a k + v * cfDen a (k+1) := by exact_mod_cast hqe
      have e2 : ((p:ℤ):ℝ) = (u:ℝ) * cfNum a k + v * cfNum a (k+1) := by exact_mod_cast hpe
      rw [e1, e2, pow_succ]
      generalize (-1:ℝ)^k = s at *
      ring
    have hE : |(q : ℝ) * α - (p : ℝ)| =
        |(u:ℝ) * ((-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k)) -
        (v:ℝ) * ((-1 : ℝ) ^ (k+1) * ((cfDen a (k+1) : ℝ) * α - cfNum a (k+1)))| := by
      rw [← hDq, abs_mul]; simp
    rw [hE]
    set E0 := (-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k) with hE0d
    set E1 := (-1 : ℝ) ^ (k+1) * ((cfDen a (k+1) : ℝ) * α - cfNum a (k+1)) with hE1d
    have hu1 : 1 ≤ u ∨ u ≤ -1 := by
      by_contra hcon
      push Not at hcon
      have hu0 : u = 0 := by omega
      rw [hu0] at hqe
      rcases le_or_gt v 0 with hv0 | hv0
      · nlinarith
      · nlinarith
    rcases hu1 with hu1 | hu1
    · have hv0 : v ≤ 0 := by
        by_contra hcon; push Not at hcon; nlinarith
      have hu1' : (1:ℝ) ≤ u := by exact_mod_cast hu1
      have hv0' : (v:ℝ) ≤ 0 := by exact_mod_cast hv0
      have : E0 ≤ (u:ℝ) * E0 - v * E1 := by nlinarith
      exact this.trans (le_abs_self _)
    · have hv0 : 1 ≤ v := by
        by_contra hcon; push Not at hcon; nlinarith
      have hu1' : (u:ℝ) ≤ -1 := by exact_mod_cast hu1
      have hv0' : (1:ℝ) ≤ v := by exact_mod_cast hv0
      have : E0 ≤ -((u:ℝ) * E0 - v * E1) := by nlinarith
      exact this.trans (neg_le_abs _)
  · intro k
    have hE0 := E_pos a α h k
    have hE1 := E_pos a α h (k+1)
    have hd := E_det a α k
    have hdec := E_dec a α h k
    obtain ⟨hq0, hqq⟩ := den_mono a h.1 k
    have hq0' : (1:ℝ) ≤ cfDen a k := by exact_mod_cast hq0
    have hqq' : (cfDen a k : ℝ) ≤ cfDen a (k+1) := by exact_mod_cast hqq
    rw [hD k]
    have hpos : (0:ℝ) < cfDen a (k+1) := by linarith
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ (by linarith)]
      nlinarith
    · rw [le_div_iff₀ hpos]
      nlinarith

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_fact_5_2 := @SetMultCost.chk_fact_5_2
