-- Prove2me | solution 1 for ConvexAlternative.exists_common_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:23:02.068349+00:00
-- url     : https://prove2.me/submissions/542846bb-2889-4fa7-8edb-734afc7eb03c

import Mathlib

set_option autoImplicit false

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {ι : Type*} [Fintype ι]
    (K : Set E) (hK : IsCompact K) (hKc : Convex ℝ K) (hKne : K.Nonempty)
    (g : ι → E → ℝ) (hg : ∀ i, ContinuousOn (g i) K) (hgc : ∀ i, ConvexOn ℝ K (g i))
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∀ ε : ℝ, 0 < ε → ∃ x ∈ K, ∑ i, w i * g i x ≤ ε) :
    ∃ x ∈ K, ∀ i, g i x ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨x, hx⟩ := hKne
    exact ⟨x, hx, fun i => isEmptyElim i⟩
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  set H : E → ℝ := fun x => Finset.univ.sup' hne (fun i => g i x) with hH
  have hHc : ContinuousOn H K := ContinuousOn.finset_sup'_apply hne (fun i _ => hg i)
  have hgH : ∀ i x, g i x ≤ H x := fun i x => Finset.le_sup' (fun i => g i x) (Finset.mem_univ i)
  obtain ⟨xs, hxsK, hmin⟩ := hK.exists_isMinOn hKne hHc
  by_cases hm : H xs ≤ 0
  · exact ⟨xs, hxsK, fun i => (hgH i xs).trans hm⟩
  exfalso
  push Not at hm
  set m := H xs
  -- the two convex sets
  set V : Set (ι → ℝ) := {y | ∃ x ∈ K, ∀ i, g i x ≤ y i}
  set N : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Iio m)
  have hNo : IsOpen N := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Iio)
  have hNc : Convex ℝ N := convex_pi (fun _ _ => convex_Iio m)
  have hVc : Convex ℝ V := by
    rintro y1 ⟨x1, hx1, h1⟩ y2 ⟨x2, hx2, h2⟩ a b ha hb hab
    refine ⟨a • x1 + b • x2, hKc hx1 hx2 ha hb hab, fun i => ?_⟩
    have := (hgc i).2 hx1 hx2 ha hb hab
    simp only [smul_eq_mul] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h1 i, h2 i]
  have hdisj : Disjoint N V := by
    rw [Set.disjoint_left]
    rintro y hyN ⟨x, hxK, hxy⟩
    have hlt : H x < m := by
      rw [hH]; simp only
      rw [Finset.sup'_lt_iff]
      intro i _
      exact lt_of_le_of_lt (hxy i) (hyN i (Set.mem_univ i))
    exact absurd (hmin hxK) (not_le.mpr hlt)
  obtain ⟨f, u, hfN, hfV⟩ := geometric_hahn_banach_open hNc hNo hVc hdisj
  set w : ι → ℝ := fun i => f (fun j => if i = j then 1 else 0) with hw
  have hfeval : ∀ y : ι → ℝ, f y = ∑ i, y i * w i := by
    intro y
    have := LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) y
    simpa [smul_eq_mul] using this
  -- w ≥ 0 using that V is upward closed
  have hwnn : ∀ i, 0 ≤ w i := by
    intro i
    by_contra hneg
    push Not at hneg
    set y0 : ι → ℝ := fun j => g j xs
    have hy0 : y0 ∈ V := ⟨xs, hxsK, fun j => le_refl _⟩
    set r : ℝ := (f y0 - u + 1) / (-w i)
    have hr : 0 ≤ r := by
      apply div_nonneg _ (by linarith)
      have := hfV y0 hy0; linarith
    set y1 : ι → ℝ := fun j => y0 j + if i = j then r else 0
    have hy1 : y1 ∈ V := ⟨xs, hxsK, fun j => by
      simp only [y1, y0]; split_ifs <;> linarith⟩
    have h1 := hfV y1 hy1
    have : f y1 = f y0 + r * w i := by
      rw [hfeval, hfeval]
      simp only [y1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [this] at h1
    have : r * w i = -(f y0 - u + 1) := by
      simp only [r]; field_simp
      rw [mul_div_assoc, div_self hneg.ne, mul_one]
    linarith
  -- evaluate on the point (m/2) 1 ∈ N
  have hhalf : (fun _ : ι => m / 2) ∈ N := fun i _ => by
    show m / 2 < m; linarith
  have hu : (m / 2) * ∑ i, w i < u := by
    have := hfN _ hhalf
    rw [hfeval] at this
    rw [Finset.mul_sum]; exact this
  have hV : ∀ x ∈ K, u ≤ ∑ i, w i * g i x := by
    intro x hx
    have := hfV (fun j => g j x) ⟨x, hx, fun j => le_refl _⟩
    rw [hfeval] at this
    simpa [mul_comm] using this
  have hS : 0 < ∑ i, w i := by
    rcases (Finset.sum_nonneg (fun i _ => hwnn i)).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hz : ∀ i, w i = 0 := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hwnn i)).1 heq.symm i
          (Finset.mem_univ i)
        exact this
      have h1 := hV xs hxsK
      simp only [hz, zero_mul, Finset.sum_const_zero] at h1 hu
      linarith
  obtain ⟨x, hxK, hx⟩ := h (fun i => w i / ∑ j, w j)
    (fun i => div_nonneg (hwnn i) hS.le)
    (by rw [← Finset.sum_div]; exact div_self hS.ne')
    (m / 2) (by linarith)
  have h1 := hV x hxK
  have : ∑ i, w i / (∑ j, w j) * g i x = (∑ i, w i * g i x) / ∑ j, w j := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [this, div_le_iff₀ hS] at hx
  nlinarith
