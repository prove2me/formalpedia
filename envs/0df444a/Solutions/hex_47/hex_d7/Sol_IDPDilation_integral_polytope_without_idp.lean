-- Prove2me | solution 1 for IDPDilation.integral_polytope_without_idp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:04:35.353067+00:00
-- url     : https://prove2.me/submissions/7d0bff4f-d69f-424f-a7a5-92b5432844c4

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

open FourBlockIP.FPT

theorem solution :
    IntegralPolytope (convexHull ℝ (castVec '' ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]} :
      Set (Fin 3 → ℤ)))) ∧
    ¬ HasIDP (convexHull ℝ (castVec '' ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]} :
      Set (Fin 3 → ℤ)))) := by
  classical
  set T : Set (Fin 3 → ℤ) := {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]} with hT
  set P := convexHull ℝ (castVec '' T) with hP
  refine ⟨⟨{![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]}, by simp [hP, hT]⟩, ?_⟩
  -- the four facet inequalities
  set S : Set (Fin 3 → ℝ) := {y | 0 ≤ y 2 ∧ y 2 ≤ 2 * y 0 ∧ y 2 ≤ 2 * y 1 ∧
    2 * y 0 + 2 * y 1 ≤ 2 + y 2} with hS
  have hSconv : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    obtain ⟨h1, h2, h3, h4⟩ := hy
    obtain ⟨g1, g2, g3, g4⟩ := hz
    simp only [hS, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left g2 hb]
    · nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left g3 hb]
    · nlinarith [mul_le_mul_of_nonneg_left h4 ha, mul_le_mul_of_nonneg_left g4 hb]
  have hTS : castVec '' T ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [hT, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
      simp [hS, castVec]
  have hPS : P ⊆ S := convexHull_min hTS hSconv
  intro hIDP
  -- the point (1,1,1) lies in 2P
  have hmem : castVec (![1, 1, 1] : Fin 3 → ℤ) ∈ ((2 : ℕ) : ℝ) • P := by
    have hc : Convex ℝ P := convex_convexHull ℝ _
    have hv : ∀ t ∈ T, castVec t ∈ P := fun t ht => subset_convexHull ℝ _ ⟨t, ht, rfl⟩
    have h0 := hv ![0, 0, 0] (by simp [hT])
    have h1 := hv ![1, 0, 0] (by simp [hT])
    have h2 := hv ![0, 1, 0] (by simp [hT])
    have h3 := hv ![1, 1, 2] (by simp [hT])
    have hm1 := hc h0 h3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hm2 := hc h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hm := hc hm1 hm2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    refine Set.mem_smul_set.mpr ⟨_, hm, ?_⟩
    funext i
    fin_cases i <;> simp [castVec] <;> norm_num
  obtain ⟨xs, hxs, hsum⟩ := hIDP 2 _ hmem
  have hineq : ∀ j, 0 ≤ xs j 2 ∧ xs j 2 ≤ 2 * xs j 0 ∧ xs j 2 ≤ 2 * xs j 1 ∧
      2 * xs j 0 + 2 * xs j 1 ≤ 2 + xs j 2 := by
    intro j
    obtain ⟨a1, a2, a3, a4⟩ := hPS (hxs j)
    simp only [castVec] at a1 a2 a3 a4
    refine ⟨by exact_mod_cast a1, by exact_mod_cast a2, by exact_mod_cast a3,
      by exact_mod_cast a4⟩
  rw [Fin.sum_univ_two] at hsum
  have e0 := congrFun hsum 0
  have e1 := congrFun hsum 1
  have e2 := congrFun hsum 2
  simp at e0 e1 e2
  obtain ⟨a1, a2, a3, a4⟩ := hineq 0
  obtain ⟨b1, b2, b3, b4⟩ := hineq 1
  omega
