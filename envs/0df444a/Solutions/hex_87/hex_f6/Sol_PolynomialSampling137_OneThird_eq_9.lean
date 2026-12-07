-- Prove2me | solution 1 for PolynomialSampling137.OneThird.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:19:12.802654+00:00
-- url     : https://prove2.me/submissions/a5fc0827-ab18-4987-9cee-dcfff1ffa393

import Mathlib
import Definitions.hex_b0.hex_b0.Def_PolynomialSampling137_OneThird_FiniteProbability

set_option autoImplicit false

open scoped ENNReal

namespace PS9
open PolynomialSampling137.OneThird

theorem mass_nonneg {α : Type*} (P : PMF α) (x : α) : 0 ≤ mass P x := ENNReal.toReal_nonneg

theorem sum_mass {α : Type*} [Fintype α] (P : PMF α) : ∑ x, mass P x = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun x _ => P.apply_ne_top x), ← tsum_fintype (L := .unconditional _),
    P.tsum_coe]
  simp

open Classical in
theorem marg_eq {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)] (R : PMF (∀ i, Ω i))
    (i : Fin n) (x : Ω i) :
    mass (marginal R i) x = ∑ y : (∀ i, Ω i), if y i = x then mass R y else 0 := by
  classical
  unfold mass marginal
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun y _ => by
    split_ifs
    · exact R.apply_ne_top y
    · exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y i = x
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]; rfl

open Classical in
theorem r_le_p {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)] (R : PMF (∀ i, Ω i))
    (i : Fin n) (y : ∀ i, Ω i) : mass R y ≤ mass (marginal R i) (y i) := by
  classical
  rw [marg_eq]
  calc mass R y = if y i = y i then mass R y else 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun y' : (∀ i, Ω i) => if y' i = y i then mass R y' else 0)
        (fun y' _ => by split_ifs; exact mass_nonneg R y'; exact le_refl 0) (Finset.mem_univ y)

open Classical in
theorem sum_marg_phi {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)] (R : PMF (∀ i, Ω i))
    (i : Fin n) (φ : Ω i → ℝ) :
    ∑ y : (∀ i, Ω i), mass R y * φ (y i) = ∑ x, mass (marginal R i) x * φ x := by
  classical
  simp only [marg_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (y i)]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_prodMass {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)] (M : ∀ i, PMF (Ω i)) :
    ∑ y : (∀ i, Ω i), productMass M y = 1 := by
  classical
  unfold productMass
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [sum_mass]

theorem gibbs {α : Type*} [Fintype α] (r q : α → ℝ) (hr : ∀ x, 0 ≤ r x) (hq : ∀ x, 0 ≤ q x)
    (hsr : ∑ x, r x = 1) (hsq : ∑ x, q x = 1) (hac : ∀ x, q x = 0 → r x = 0) :
    0 ≤ ∑ x, r x * Real.log (r x / q x) := by
  have key : ∀ x, r x - q x ≤ r x * Real.log (r x / q x) := by
    intro x
    rcases (hr x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [hq x]
    · have hqpos : 0 < q x := (hq x).lt_of_ne (fun h => (hac x h.symm ▸ hpos).ne' rfl)
      have := Real.one_sub_inv_le_log_of_pos (div_pos hpos hqpos)
      rw [inv_div] at this
      calc r x - q x = r x * (1 - q x / r x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left this hpos.le
  have := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => key x)
  rw [Finset.sum_sub_distrib, hsr, hsq, sub_self] at this
  exact this

theorem guard_eq {α : Type*} [Fintype α] (r q : α → ℝ) :
    (∑ y, if r y = 0 then 0 else r y * Real.log (r y / q y)) = ∑ y, r y * Real.log (r y / q y) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rw [h, zero_mul]
  · rfl

theorem main (n : ℕ) (Ω : Fin n → Type*) [∀ i, Fintype (Ω i)] (R : PMF (∀ i, Ω i))
    (M : ∀ i, PMF (Ω i)) :
    relativeEntropy (mass R) (productMass M) =
      totalCorrelation R + ∑ i, relativeEntropy (mass (marginal R i)) (mass (M i)) := by
  classical
  unfold totalCorrelation relativeEntropy
  by_cases hac : ∀ i x, mass (M i) x = 0 → mass (marginal R i) x = 0
  · have hacL : ∀ y, productMass M y = 0 → mass R y = 0 := by
      intro y hy
      unfold productMass at hy
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hy
      exact le_antisymm ((r_le_p R i y).trans (hac i _ hi).le) (mass_nonneg R y)
    have hacT : ∀ y, productMass (marginal R) y = 0 → mass R y = 0 := by
      intro y hy
      unfold productMass at hy
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hy
      exact le_antisymm ((r_le_p R i y).trans hi.le) (mass_nonneg R y)
    rw [if_pos hacL, if_pos hacT]
    rw [Finset.sum_congr rfl (fun i _ => if_pos (hac i))]
    simp only [guard_eq]
    -- nonnegativity
    have hB : 0 ≤ ∑ y, mass R y * Real.log (mass R y / productMass (marginal R) y) :=
      gibbs _ _ (mass_nonneg R) (fun y => Finset.prod_nonneg fun i _ => mass_nonneg _ _)
        (sum_mass R) (sum_prodMass _) hacT
    have hC : ∀ i, 0 ≤ ∑ x, mass (marginal R i) x * Real.log (mass (marginal R i) x / mass (M i) x) :=
      fun i => gibbs _ _ (mass_nonneg _) (mass_nonneg _) (sum_mass _) (sum_mass _) (hac i)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hC i), ← ENNReal.ofReal_add hB
      (Finset.sum_nonneg fun i _ => hC i)]
    congr 1
    -- the identity
    simp only [← sum_marg_phi R _ (fun x => Real.log (mass (marginal R _) x / mass (M _) x))]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, ← mul_add]
    by_cases hr : mass R y = 0
    · rw [hr, zero_mul, zero_mul]
    have hrpos : 0 < mass R y := (mass_nonneg R y).lt_of_ne (Ne.symm hr)
    have hp : ∀ i, 0 < mass (marginal R i) (y i) := fun i => hrpos.trans_le (r_le_p R i y)
    have hm : ∀ i, 0 < mass (M i) (y i) := fun i =>
      (mass_nonneg _ _).lt_of_ne (fun h => (hp i).ne' (hac i _ h.symm))
    congr 1
    have hP : 0 < productMass (marginal R) y := Finset.prod_pos fun i _ => hp i
    have hM : 0 < productMass M y := Finset.prod_pos fun i _ => hm i
    rw [← Real.log_prod (fun i _ => (div_pos (hp i) (hm i)).ne'), ← Real.log_mul
      (div_pos hrpos hP).ne' (Finset.prod_pos fun i _ => div_pos (hp i) (hm i)).ne']
    congr 1
    rw [Finset.prod_div_distrib]
    unfold productMass
    have hP' : (∏ i, mass (marginal R i) (y i)) ≠ 0 := by unfold productMass at hP; exact hP.ne'
    field_simp
  · push_neg at hac
    obtain ⟨i, x, hm0, hp0⟩ := hac
    have hKi : (if ∀ x, mass (M i) x = 0 → mass (marginal R i) x = 0 then
        ENNReal.ofReal (∑ x, if mass (marginal R i) x = 0 then 0 else
          mass (marginal R i) x * Real.log (mass (marginal R i) x / mass (M i) x)) else ⊤) = ⊤ := by
      rw [if_neg]; push_neg; exact ⟨x, hm0, hp0⟩
    have hsum : (∑ j, (if ∀ x, mass (M j) x = 0 → mass (marginal R j) x = 0 then
        ENNReal.ofReal (∑ x, if mass (marginal R j) x = 0 then 0 else
          mass (marginal R j) x * Real.log (mass (marginal R j) x / mass (M j) x)) else ⊤)) = ⊤ := by
      rw [ENNReal.sum_eq_top]; exact ⟨i, Finset.mem_univ _, hKi⟩
    rw [hsum, add_top]
    rw [if_neg]
    push_neg
    rw [marg_eq] at hp0
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp0
    have hyi : y i = x := by by_contra h; rw [if_neg h] at hy; exact hy rfl
    rw [if_pos hyi] at hy
    refine ⟨y, ?_, hy⟩
    unfold productMass
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hyi ▸ hm0)

end PS9

open PolynomialSampling137.OneThird in
theorem solution (n : ℕ) (Ω : Fin n → Type*) [∀ i, Fintype (Ω i)] (R : PMF (∀ i, Ω i))
    (M : ∀ i, PMF (Ω i)) :
    relativeEntropy (mass R) (productMass M) =
      totalCorrelation R + ∑ i, relativeEntropy (mass (marginal R i)) (mass (M i)) :=
  PS9.main n Ω R M
