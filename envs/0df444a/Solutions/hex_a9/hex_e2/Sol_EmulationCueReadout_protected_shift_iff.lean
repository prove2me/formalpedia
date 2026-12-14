-- Prove2me | solution 1 for EmulationCueReadout.protected_shift_iff
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:46:38.806641+00:00
-- url     : https://prove2.me/submissions/d41a31fd-f45d-41d8-9144-163350a65153

import Mathlib

open scoped BigOperators

theorem solution (n m : Nat) (target cap : Fin n → ℝ)
    (cue : Fin m → Fin n → ℝ) (tol : Fin m → ℝ) (t : ℝ)
    (hc : ∀ j, 0 ≤ cap j) (htol : ∀ i, 0 ≤ tol i) :
    (∃ change : Fin n → ℝ, (∀ j, |change j| ≤ cap j) ∧
      (∀ i, |∑ j, cue i j * change j| ≤ tol i) ∧
      (∑ j, target j * change j) = t) ↔
    ∀ coeff : Fin m → ℝ,
      |t| ≤ (∑ j, cap j * |target j - ∑ i, coeff i * cue i j|) +
        ∑ i, tol i * |coeff i| := by
  constructor
  · rintro ⟨x, hx, hcue, ht⟩ c
    have hswap : (∑ j, (∑ i, c i * cue i j) * x j) = ∑ i, c i * (∑ j, cue i j * x j) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    have key : t = (∑ j, (target j - ∑ i, c i * cue i j) * x j) + ∑ i, c i * (∑ j, cue i j * x j) := by
      rw [← hswap, ← Finset.sum_add_distrib, ← ht]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [key]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hcue i) (abs_nonneg _)
  · intro H
    by_contra hne
    let F : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin m → ℝ) × ℝ) :=
      fun p => ((fun i => (∑ j, cue i j * p.1 j) + p.2 i), ∑ j, target j * p.1 j)
    have hFlin : IsLinearMap ℝ F := by
      constructor
      · intro p q
        refine Prod.ext (funext fun i => ?_) ?_
        · simp only [F, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        · simp only [F, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      · intro r p
        refine Prod.ext (funext fun i => ?_) ?_
        · simp only [F, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl; intro j _; ring
        · simp only [F, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
    have hFc : Continuous F := by
      have := (hFlin.mk' F).continuous_of_finiteDimensional
      exact this
    let B : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
      (Set.univ.pi fun j => Set.Icc (-cap j) (cap j)) ×ˢ (Set.univ.pi fun i => Set.Icc (-tol i) (tol i))
    have hBc : IsCompact B :=
      (isCompact_univ_pi fun j => isCompact_Icc).prod (isCompact_univ_pi fun i => isCompact_Icc)
    have hBconv : Convex ℝ B :=
      (convex_pi fun j _ => convex_Icc _ _).prod (convex_pi fun i _ => convex_Icc _ _)
    have hKc : IsCompact (F '' B) := hBc.image hFc
    have hKconv : Convex ℝ (F '' B) := hBconv.is_linear_image hFlin
    have hnot : ((0 : Fin m → ℝ), t) ∉ F '' B := by
      rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
      apply hne
      refine ⟨x, fun j => abs_le.mpr (hx j (Set.mem_univ j)), fun i => ?_, ?_⟩
      · have h1 := congrFun (congrArg Prod.fst hxy) i
        simp only [F, Pi.zero_apply] at h1
        have h3 : ∑ j, cue i j * x j = -(y i) := by linarith
        rw [h3, abs_neg]
        exact abs_le.mpr (hy i (Set.mem_univ i))
      · have h2 := congrArg Prod.snd hxy
        simpa [F] using h2
    obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed hKconv hKc
      (convex_singleton ((0 : Fin m → ℝ), t)) isClosed_singleton
      (Set.disjoint_singleton_right.mpr hnot)
    have hft := hfv _ (Set.mem_singleton _)
    have hrep : ∀ p : (Fin m → ℝ) × ℝ,
        f p = (∑ i, p.1 i * f ((Pi.single i 1 : Fin m → ℝ), 0)) + p.2 * f (0, 1) := by
      intro p
      have hp : p = (∑ i, p.1 i • ((Pi.single i 1 : Fin m → ℝ), (0:ℝ)))
          + p.2 • ((0 : Fin m → ℝ), (1:ℝ)) := by
        refine Prod.ext ?_ ?_
        · funext k
          rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
          simp [Pi.single_apply]
        · rw [Prod.snd_add, Prod.snd_sum]
          simp
      conv_lhs => rw [hp]
      rw [map_add, map_sum]
      simp only [map_smul, smul_eq_mul]
    set a : Fin m → ℝ := fun i => f ((Pi.single i 1 : Fin m → ℝ), 0) with ha
    set b : ℝ := f (0, 1) with hb
    let sg : ℝ → ℝ := fun r => if 0 ≤ r then 1 else -1
    have hsg : ∀ r, r * sg r = |r| := by
      intro r
      simp only [sg]
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
    have hsg1 : ∀ r, |sg r| = 1 := by
      intro r
      simp only [sg]
      split_ifs <;> simp
    let x : Fin n → ℝ := fun j => cap j * sg (∑ i, a i * cue i j + b * target j)
    let y : Fin m → ℝ := fun i => tol i * sg (a i)
    have hxyB : (x, y) ∈ B := by
      refine ⟨fun j _ => ?_, fun i _ => ?_⟩
      · show x j ∈ Set.Icc (-cap j) (cap j)
        rw [Set.mem_Icc, ← abs_le]
        simp only [x]
        rw [abs_mul, abs_of_nonneg (hc j), hsg1, mul_one]
      · show y i ∈ Set.Icc (-tol i) (tol i)
        rw [Set.mem_Icc, ← abs_le]
        simp only [y]
        rw [abs_mul, abs_of_nonneg (htol i), hsg1, mul_one]
    have hval : f (F (x, y)) = (∑ j, cap j * |∑ i, a i * cue i j + b * target j|)
        + ∑ i, tol i * |a i| := by
      rw [hrep]
      show (∑ i, ((∑ j, cue i j * x j) + y i) * a i) + (∑ j, target j * x j) * b = _
      have e1 : (∑ i, ((∑ j, cue i j * x j) + y i) * a i)
          = (∑ j, x j * ∑ i, a i * cue i j) + ∑ i, y i * a i := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _; ring
      rw [e1, Finset.sum_mul, add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        rw [← hsg]
        simp only [x]
        ring
      · apply Finset.sum_congr rfl; intro i _
        rw [← hsg]
        simp only [y]
        ring
    set D := (∑ j, cap j * |∑ i, a i * cue i j + b * target j|) + ∑ i, tol i * |a i| with hD
    have hD0 : 0 ≤ D := by
      apply add_nonneg
      · exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (abs_nonneg _)
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (htol i) (abs_nonneg _)
    have hlt : D < t * b := by
      have h1 := hfu (F (x, y)) ⟨(x, y), hxyB, rfl⟩
      have h2 : f ((0 : Fin m → ℝ), t) = t * b := by
        rw [hrep]; simp
      rw [hval] at h1
      linarith
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hlt
      linarith
    have hH := H (fun i => -a i / b)
    have e3 : ∀ j, |target j - ∑ i, (-a i / b) * cue i j|
        = |∑ i, a i * cue i j + b * target j| / |b| := by
      intro j
      have : ∑ i, (-a i / b) * cue i j = -(∑ i, a i * cue i j) / b := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [this, ← abs_div]
      congr 1
      field_simp
      ring
    have e4 : ∀ i, |(-a i / b)| = |a i| / |b| := by
      intro i; rw [abs_div, abs_neg]
    simp only [e3, e4] at hH
    have e5 : (∑ j, cap j * (|∑ i, a i * cue i j + b * target j| / |b|))
        + (∑ i, tol i * (|a i| / |b|)) = D / |b| := by
      rw [hD, add_div, Finset.sum_div, Finset.sum_div]
      congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; ring)
    rw [e5, le_div_iff₀ (abs_pos.mpr hb0)] at hH
    have : t * b ≤ |t| * |b| := by rw [← abs_mul]; exact le_abs_self _
    linarith
