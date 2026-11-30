-- Prove2me | solution 1 for FoundationsML.MultiClass.deep_boosting_fsum_fmaxsum_convex_and_maxsum_derivative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:16.443811+00:00
-- url     : https://prove2.me/submissions/111850a4-14b7-427c-8a6f-87971dc1885c

import Mathlib

open Finset in
theorem solution {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {m N : ℕ}
    (x : Fin m → X) (y : Fin m → L) (h : Fin N → X → L → ℝ) (Λ : Fin N → ℝ) (Φ : ℝ → ℝ) :
    let g : (Fin N → ℝ) → Fin m → L → ℝ := fun α i l => ∑ j, α j * (h j (x i) (y i) - h j (x i) l)
    let ρh : Fin N → Fin m → ℝ := fun j i =>
      (univ.erase (y i)).inf' univ_nontrivial.erase_nonempty (fun l => h j (x i) (y i) - h j (x i) l)
    let Fsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      ∑ l ∈ univ.erase (y i), Φ (1 - g α i l)) + ∑ j, Λ j * α j
    let Fmaxsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      Φ (1 - ∑ j, α j * ρh j i)) + ∑ j, Λ j * α j
    (ConvexOn ℝ Set.univ Φ → ConvexOn ℝ Set.univ Fsum ∧ ConvexOn ℝ Set.univ Fmaxsum) ∧
    (∀ Φ' : ℝ → ℝ, (∀ u, HasDerivAt Φ (Φ' u) u) → ∀ (α : Fin N → ℝ) (k : Fin N),
      HasDerivAt (fun η : ℝ => Fmaxsum (α + η • Pi.single k 1))
        (-(1 / m) * (∑ i, Φ' (1 - ∑ j, α j * ρh j i) * ρh k i) + Λ k) 0) := by
  intro g ρh Fsum Fmaxsum
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  -- generic: a function of the form (1/m) Σ_q Φ(1 - ℓ_q α) + Λ·α, with ℓ_q linear, is convex
  have hlinΛ : ∀ (α β : Fin N → ℝ) (a b : ℝ), ∑ j, Λ j * (a • α + b • β) j =
      a * ∑ j, Λ j * α j + b * ∑ j, Λ j * β j := by
    intro α β a b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j _; ring
  have hlin : ∀ (c : Fin N → ℝ) (α β : Fin N → ℝ) (a b : ℝ), a + b = 1 →
      1 - ∑ j, (a • α + b • β) j * c j = a * (1 - ∑ j, α j * c j) + b * (1 - ∑ j, β j * c j) := by
    intro c α β a b hab
    have : ∑ j, (a • α + b • β) j * c j = a * ∑ j, α j * c j + b * ∑ j, β j * c j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro j _; ring
    rw [this]; linear_combination -hab
  refine ⟨fun hconv => ⟨⟨convex_univ, ?_⟩, ⟨convex_univ, ?_⟩⟩, ?_⟩
  · intro α _ β _ a b ha hb hab
    simp only [Fsum, smul_eq_mul]
    rw [hlinΛ]
    have hterm : ∀ i, ∀ l, Φ (1 - g (a • α + b • β) i l) ≤ a * Φ (1 - g α i l) + b * Φ (1 - g β i l) := by
      intro i l
      have e := hlin (fun j => h j (x i) (y i) - h j (x i) l) α β a b hab
      simp only [g]
      rw [e]
      have hc := hconv.2 (Set.mem_univ (1 - g α i l)) (Set.mem_univ (1 - g β i l)) ha hb hab
      simpa [smul_eq_mul, g] using hc
    have hs : ∑ i, ∑ l ∈ univ.erase (y i), Φ (1 - g (a • α + b • β) i l) ≤
        a * ∑ i, ∑ l ∈ univ.erase (y i), Φ (1 - g α i l) +
        b * ∑ i, ∑ l ∈ univ.erase (y i), Φ (1 - g β i l) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro i _
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun l _ => hterm i l
    have := mul_le_mul_of_nonneg_left hs hm0
    nlinarith
  · intro α _ β _ a b ha hb hab
    simp only [Fmaxsum, smul_eq_mul]
    rw [hlinΛ]
    have hterm : ∀ i, Φ (1 - ∑ j, (a • α + b • β) j * ρh j i) ≤
        a * Φ (1 - ∑ j, α j * ρh j i) + b * Φ (1 - ∑ j, β j * ρh j i) := by
      intro i
      rw [hlin (fun j => ρh j i) α β a b hab]
      have hc := hconv.2 (Set.mem_univ (1 - ∑ j, α j * ρh j i))
        (Set.mem_univ (1 - ∑ j, β j * ρh j i)) ha hb hab
      simpa [smul_eq_mul] using hc
    have hs : ∑ i, Φ (1 - ∑ j, (a • α + b • β) j * ρh j i) ≤
        a * ∑ i, Φ (1 - ∑ j, α j * ρh j i) + b * ∑ i, Φ (1 - ∑ j, β j * ρh j i) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => hterm i
    have := mul_le_mul_of_nonneg_left hs hm0
    nlinarith
  · intro Φ' hΦ' α k
    have hs1 : ∀ (c : Fin N → ℝ) (η : ℝ), ∑ j, (α + η • Pi.single k 1 : Fin N → ℝ) j * c j =
        ∑ j, α j * c j + η * c k := by
      intro c η
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    have hline : ∀ η : ℝ, Fmaxsum (α + η • Pi.single k 1) = (1 / m) * (∑ i,
        Φ (1 - ∑ j, α j * ρh j i - η * ρh k i)) + (∑ j, Λ j * α j + Λ k * η) := by
      intro η
      simp only [Fmaxsum]
      have e2 : ∑ j, Λ j * (α + η • Pi.single k 1 : Fin N → ℝ) j = ∑ j, Λ j * α j + Λ k * η := by
        have := hs1 Λ η
        rw [show ∑ j, Λ j * (α + η • Pi.single k 1 : Fin N → ℝ) j = ∑ j, (α + η • Pi.single k 1 : Fin N → ℝ) j * Λ j from
          sum_congr rfl fun j _ => mul_comm _ _, this,
          show ∑ j, α j * Λ j = ∑ j, Λ j * α j from sum_congr rfl fun j _ => mul_comm _ _]
        ring
      rw [e2]
      congr 2
      apply sum_congr rfl; intro i _
      rw [hs1 (fun j => ρh j i) η]; ring_nf
    have hfun : (fun η : ℝ => Fmaxsum (α + η • Pi.single k 1)) = fun η => (1 / m) * (∑ i,
        Φ (1 - ∑ j, α j * ρh j i - η * ρh k i)) + (∑ j, Λ j * α j + Λ k * η) := funext hline
    rw [hfun]
    have hterm : ∀ i, HasDerivAt (fun η : ℝ => Φ (1 - ∑ j, α j * ρh j i - η * ρh k i))
        (Φ' (1 - ∑ j, α j * ρh j i) * (-(ρh k i))) 0 := by
      intro i
      have hin : HasDerivAt (fun η : ℝ => 1 - ∑ j, α j * ρh j i - η * ρh k i) (-(ρh k i)) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const (ρh k i)).const_sub (1 - ∑ j, α j * ρh j i)
        simpa using this
      have := (hΦ' (1 - ∑ j, α j * ρh j i - 0 * ρh k i)).comp 0 hin
      simp only [zero_mul, sub_zero] at this
      exact this
    have hs := HasDerivAt.fun_sum (u := univ) (fun i _ => hterm i)
    have hs2 := (hs.const_mul (1 / (m : ℝ))).add
      (((hasDerivAt_id (0 : ℝ)).const_mul (Λ k)).const_add (∑ j, Λ j * α j))
    have hval : 1 / (m : ℝ) * (∑ i, Φ' (1 - ∑ j, α j * ρh j i) * -ρh k i) + Λ k * 1 =
        -(1 / m) * (∑ i, Φ' (1 - ∑ j, α j * ρh j i) * ρh k i) + Λ k := by
      simp only [mul_neg, sum_neg_distrib, mul_one]; ring
    exact hs2.congr_deriv hval
