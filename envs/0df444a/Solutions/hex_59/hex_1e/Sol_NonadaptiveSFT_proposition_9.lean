-- Prove2me | solution 1 for NonadaptiveSFT.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:24:23.172178+00:00
-- url     : https://prove2.me/submissions/40de35c1-0bd9-4699-8d66-0c584f3610d9

import Mathlib
import Definitions.hex_76.hex_e0.Def_NonadaptiveSFT_Subgroups

section
namespace NonadaptiveSFT.Dev.Prop8

open NonadaptiveSFT

noncomputable def psi {a : ℕ} (x : ZMod (2 ^ a)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (2 : ℂ) ^ a)

lemma chi_eq_psi {a d : ℕ} (f t : G a d) : chi f t = psi (pair f t) := rfl

lemma psi_zero {a : ℕ} : psi (0 : ZMod (2 ^ a)) = 1 := by
  simp [psi]

lemma exp_mod (n m : ℕ) (hn : (n : ℂ) ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((m % n : ℕ) : ℂ) / (n : ℂ)) := by
  have hm : (m : ℂ) = n * ((m / n : ℕ) : ℂ) + ((m % n : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod m n).symm
  have : 2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ) =
      2 * Real.pi * Complex.I * ((m % n : ℕ) : ℂ) / (n : ℂ) +
        ((m / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hm]; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma psi_add {a : ℕ} (x y : ZMod (2 ^ a)) : psi (x + y) = psi x * psi y := by
  unfold psi
  rw [← Complex.exp_add, ZMod.val_add]
  have hn : (((2 ^ a : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero _ two_ne_zero
  have : 2 * Real.pi * Complex.I * (x.val : ℂ) / (2 : ℂ) ^ a +
      2 * Real.pi * Complex.I * (y.val : ℂ) / (2 : ℂ) ^ a =
      2 * Real.pi * Complex.I * ((x.val + y.val : ℕ) : ℂ) / ((2 ^ a : ℕ) : ℂ) := by
    push_cast; ring
  rw [this, exp_mod _ _ hn]
  push_cast; rfl

lemma psi_neg_conj {a : ℕ} (x : ZMod (2 ^ a)) : (starRingEnd ℂ) (psi x) = psi (-x) := by
  have h1 : psi x * psi (-x) = 1 := by rw [← psi_add]; simp [psi_zero]
  have h2 : psi x * (starRingEnd ℂ) (psi x) = 1 := by
    unfold psi
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((x.val : ℂ)) / (2 : ℂ) ^ a) =
        -(2 * Real.pi * Complex.I * ((x.val : ℂ)) / (2 : ℂ) ^ a) := by
      simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.conj_natCast]
      ring
    rw [this]; simp
  have hne : psi x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma psi_eq_one {a : ℕ} (x : ZMod (2 ^ a)) : psi x = 1 ↔ x = 0 := by
  constructor
  · intro h
    unfold psi at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hn : (2 : ℂ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have : (x.val : ℂ) = (k : ℂ) * (2 : ℂ) ^ a := by
      have h' : 2 * Real.pi * Complex.I * (x.val : ℂ) =
          k * (2 * Real.pi * Complex.I) * (2 : ℂ) ^ a := by
        rw [← hk]; field_simp
      apply mul_left_cancel₀ hpi
      linear_combination h'
    have h2 : (x.val : ℤ) = k * 2 ^ a := by exact_mod_cast this
    have hlt : x.val < 2 ^ a := ZMod.val_lt x
    have hk0 : 0 ≤ k := by
      by_contra hneg
      push_neg at hneg
      have : k * 2 ^ a < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
      have : (0:ℤ) ≤ x.val := by positivity
      linarith
    have hk1 : k < 1 := by
      by_contra hge
      push_neg at hge
      have : (2:ℤ) ^ a ≤ k * 2 ^ a := by nlinarith [pow_pos (by norm_num : (0:ℤ) < 2) a]
      have : (x.val : ℤ) < 2 ^ a := by exact_mod_cast hlt
      linarith
    have : k = 0 := by omega
    subst this
    have h3 : (x.val : ℤ) = 0 := by rw [h2]; simp
    exact (ZMod.val_eq_zero x).mp (by exact_mod_cast h3)
  · rintro rfl; exact psi_zero

lemma pair_add_left {a d : ℕ} (f g t : G a d) : pair (f + g) t = pair f t + pair g t := by
  simp [pair, add_mul, Finset.sum_add_distrib]

lemma pair_add_right {a d : ℕ} (f s t : G a d) : pair f (s + t) = pair f s + pair f t := by
  simp [pair, mul_add, Finset.sum_add_distrib]

lemma pair_neg_right {a d : ℕ} (f t : G a d) : pair f (-t) = - pair f t := by
  simp [pair]

lemma pair_zero_left {a d : ℕ} (t : G a d) : pair (0 : G a d) t = 0 := by
  simp [pair]

lemma chi_add_left {a d : ℕ} (f g t : G a d) : chi (f + g) t = chi f t * chi g t := by
  simp only [chi_eq_psi, pair_add_left, psi_add]

lemma chi_add_right {a d : ℕ} (f s t : G a d) : chi f (s + t) = chi f s * chi f t := by
  simp only [chi_eq_psi, pair_add_right, psi_add]

lemma chi_conj {a d : ℕ} (f t : G a d) : (starRingEnd ℂ) (chi f t) = chi f (-t) := by
  simp only [chi_eq_psi, pair_neg_right, psi_neg_conj]

lemma chi_zero_left {a d : ℕ} (t : G a d) : chi (0 : G a d) t = 1 := by
  simp [chi_eq_psi, pair_zero_left, psi_zero]

lemma chi_nontrivial {a d : ℕ} (h : G a d) (hh : h ≠ 0) : ∃ u : G a d, chi h u ≠ 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
    by_contra hc; push_neg at hc; exact hh (funext hc)
  refine ⟨Pi.single i 1, ?_⟩
  rw [chi_eq_psi, Ne, psi_eq_one]
  simpa [pair, Pi.single_apply] using hi

lemma sum_chi_univ {a d : ℕ} (h : G a d) :
    ∑ u : G a d, chi h u = if h = 0 then ((2 : ℂ) ^ (a * d)) else 0 := by
  classical
  split_ifs with hh
  · subst hh
    simp only [chi_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp [Fintype.card_fun, ZMod.card, pow_mul]
  · obtain ⟨u0, hu0⟩ := chi_nontrivial h hh
    have hS : ∑ u : G a d, chi h u = chi h u0 * ∑ u : G a d, chi h u := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft u0) _ _ (fun u => by
        simp [chi_add_right])).symm
    have : (1 - chi h u0) * ∑ u : G a d, chi h u = 0 := by linear_combination hS
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (sub_eq_zero.mp h').symm hu0
    · exact h'

end NonadaptiveSFT.Dev.Prop8

namespace NonadaptiveSFT

end NonadaptiveSFT
end

section
namespace NonadaptiveSFT.Dev.Prop9

open NonadaptiveSFT NonadaptiveSFT.Dev.Prop8

lemma chi_neg_left {a d : ℕ} (g t : G a d) : chi (-g) t = (starRingEnd ℂ) (chi g t) := by
  rw [chi_conj]
  unfold chi
  have h1 : pair (-g) t = pair g (-t) := by
    rw [pair_neg_right]
    simp [pair, Finset.sum_neg_distrib]
  rw [h1]

lemma orth {a d : ℕ} (f g : G a d) :
    ∑ t : G a d, chi f t * (starRingEnd ℂ) (chi g t)
      = if f = g then ((2 : ℂ) ^ (a * d)) else 0 := by
  have : ∀ t : G a d, chi f t * (starRingEnd ℂ) (chi g t) = chi (f - g) t := by
    intro t
    rw [sub_eq_add_neg, chi_add_left, chi_neg_left]
  simp_rw [this]
  rw [sum_chi_univ]
  simp [sub_eq_zero]

lemma hproj_orth {a d : ℕ} (v : G a d) (j : ℕ) (R : G a d → ℂ) (f : G a d)
    (hf : f ∈ coset v j) :
    ∑ t : G a d, hproj v j R t * (starRingEnd ℂ) (chi f t) = (2 : ℂ) ^ (a * d) * hat R f := by
  unfold hproj
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ g ∈ coset v j, ∑ t : G a d, hat R g * chi g t * (starRingEnd ℂ) (chi f t)
      = hat R g * (if g = f then ((2 : ℂ) ^ (a * d)) else 0) := by
    intro g _
    rw [← orth, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  rw [Finset.sum_congr rfl this]
  rw [Finset.sum_eq_single f]
  · simp; ring
  · intro g _ hg; simp [hg]
  · intro h; exact absurd hf h

lemma part1 (a d : ℕ) (v : G a d) (j : ℕ) (R : G a d → ℂ) :
    (1 / (2 : ℝ) ^ (a * d)) * ∑ t, ‖hproj v j R t‖ ^ 2 = Wstat v j R := by
  have key : ∑ t : G a d, hproj v j R t * (starRingEnd ℂ) (hproj v j R t)
      = (2 : ℂ) ^ (a * d) * ∑ f ∈ coset v j, hat R f * (starRingEnd ℂ) (hat R f) := by
    have : ∀ t, hproj v j R t * (starRingEnd ℂ) (hproj v j R t)
        = ∑ f ∈ coset v j, (starRingEnd ℂ) (hat R f) * (hproj v j R t * (starRingEnd ℂ) (chi f t)) := by
      intro t
      conv_lhs => rw [show (starRingEnd ℂ) (hproj v j R t)
        = ∑ f ∈ coset v j, (starRingEnd ℂ) (hat R f) * (starRingEnd ℂ) (chi f t) by
          unfold hproj; simp [map_sum]]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun f _ => by ring)
    simp_rw [this]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun f hf => ?_)
    have hf' : f ∈ coset v j := hf
    rw [← Finset.mul_sum, hproj_orth v j R f hf']
    ring
  have hc : ((∑ t : G a d, ‖hproj v j R t‖ ^ 2 : ℝ) : ℂ)
      = (2 : ℂ) ^ (a * d) * ((Wstat v j R : ℝ) : ℂ) := by
    unfold Wstat
    push_cast
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at key
    push_cast at key
    exact key
  have : (∑ t : G a d, ‖hproj v j R t‖ ^ 2 : ℝ) = (2 : ℝ) ^ (a * d) * Wstat v j R := by
    exact_mod_cast hc
  rw [this]
  field_simp

lemma part2 (a d : ℕ) (v : G a d) (j : ℕ) (R : G a d → ℂ) (f : G a d) (hf : f ∈ coset v j) :
    ‖hat R f‖ ≤ Fstat v j R ∧ Fstat v j R ≤ Real.sqrt (Wstat v j R) := by
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ (a * d) := by positivity
  constructor
  · have h := hproj_orth v j R f hf
    have h2 : ‖(2 : ℂ) ^ (a * d) * hat R f‖ = (2 : ℝ) ^ (a * d) * ‖hat R f‖ := by
      rw [norm_mul]; simp
    have h3 : ‖∑ t : G a d, hproj v j R t * (starRingEnd ℂ) (chi f t)‖
        ≤ ∑ t : G a d, ‖hproj v j R t‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      have : ‖chi f t‖ = 1 := by
        unfold chi
        have e : 2 * (Real.pi : ℂ) * Complex.I * (((pair f t).val : ℕ) : ℂ) / (2 : ℂ) ^ a
            = ((2 * Real.pi * ((pair f t).val : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [e, Complex.norm_exp_ofReal_mul_I]
      simp [norm_mul, this]
    rw [h, h2] at h3
    unfold Fstat
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hNpos]
    linarith
  · have hW := part1 a d v j R
    have hW0 : 0 ≤ Wstat v j R := Finset.sum_nonneg fun _ _ => by positivity
    have hF0 : 0 ≤ Fstat v j R := by
      unfold Fstat
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    apply Real.le_sqrt_of_sq_le
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (G a d))
      (fun _ => (1 : ℝ)) (fun t => ‖hproj v j R t‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at cs
    have hcard : (Fintype.card (G a d) : ℝ) = (2 : ℝ) ^ (a * d) := by
      simp [Fintype.card_fun, ZMod.card, pow_mul]
    rw [hcard] at cs
    unfold Fstat
    rw [← hW]
    set S := ∑ t : G a d, ‖hproj v j R t‖
    set Q := ∑ t : G a d, ‖hproj v j R t‖ ^ 2
    have : (1 / (2 : ℝ) ^ (a * d) * S) ^ 2 = S ^ 2 / ((2 : ℝ) ^ (a * d)) ^ 2 := by
      field_simp
    rw [this]
    rw [div_le_iff₀ (by positivity)]
    calc S ^ 2 ≤ (2 : ℝ) ^ (a * d) * Q := cs
      _ = _ := by field_simp

end NonadaptiveSFT.Dev.Prop9

namespace NonadaptiveSFT

open NonadaptiveSFT.Dev.Prop9 in
theorem chk_proposition_9 (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (v : G a d) (j : ℕ) (hj : j ≤ a * d)
    (R : G a d → ℂ) :
    (1 / (2 : ℝ) ^ (a * d)) * ∑ t, ‖hproj v j R t‖ ^ 2 = Wstat v j R ∧
    (∀ f ∈ coset v j, ‖hat R f‖ ≤ Fstat v j R ∧ Fstat v j R ≤ Real.sqrt (Wstat v j R)) ∧
    (∀ T : ℝ, (∃ f ∈ coset v j, T ≤ ‖hat R f‖) → T ≤ Fstat v j R) := by
  refine ⟨part1 a d v j R, fun f hf => part2 a d v j R f hf, ?_⟩
  rintro T ⟨f, hf, hT⟩
  exact hT.trans (part2 a d v j R f hf).1

end NonadaptiveSFT
end

theorem solution : type_of% @NonadaptiveSFT.chk_proposition_9 := @NonadaptiveSFT.chk_proposition_9
