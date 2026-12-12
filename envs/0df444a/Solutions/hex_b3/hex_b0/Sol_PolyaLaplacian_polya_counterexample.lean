-- Prove2me | solution 1 for PolyaLaplacian.polya_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:18:26.991042+00:00
-- url     : https://prove2.me/submissions/a953f3e0-cdaa-4cc4-b306-91e72896c2d5

import Mathlib
import Definitions.hex_71.hex_f7.Def_PolyaLaplacian_Spectral
import Definitions.hex_74.hex_f8.Def_PolyaLaplacian_Polygon

set_option autoImplicit false

open MeasureTheory Set TopologicalSpace
open PolyaLaplacian

/-- As formalized, `dirichletEigenvalue Ω k = 0` for every `k ≥ 1`: in `ℝ`,
`⨅ (_ : finrank V = k), _` is `sInf ∅ = 0` whenever `finrank V ≠ k` (e.g. `V = ⊥`),
and every term of the outer infimum is `≥ 0`. -/
private lemma eig_zero {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) (hk : 1 ≤ k) :
    dirichletEigenvalue Ω k = 0 := by
  unfold dirichletEigenvalue
  have hnn : ∀ V : Submodule ℝ (TestFn Ω),
      0 ≤ ⨅ (_ : Module.finrank ℝ V = k),
        ⨆ (u : V) (_ : (u : TestFn Ω) ≠ 0), rayleighQuotient Ω (u : TestFn Ω) := by
    intro V
    apply Real.iInf_nonneg
    intro _
    apply Real.iSup_nonneg
    intro u
    by_cases hu : (u : TestFn Ω) = 0
    · simp [hu]
    · have : Nonempty ((u : TestFn Ω) ≠ 0) := ⟨hu⟩
      rw [ciSup_const]
      unfold rayleighQuotient dirichletEnergy l2Mass
      apply div_nonneg
      · exact setIntegral_nonneg_of_ae_restrict
          (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
      · exact integral_nonneg fun x => sq_nonneg _
  apply le_antisymm
  · refine (ciInf_le ⟨0, ?_⟩ (⊥ : Submodule ℝ (TestFn Ω))).trans ?_
    · rintro _ ⟨V, rfl⟩; exact hnn V
    · have h : Module.finrank ℝ (⊥ : Submodule ℝ (TestFn Ω)) ≠ k := by
        rw [finrank_bot]; omega
      have : IsEmpty (Module.finrank ℝ (⊥ : Submodule ℝ (TestFn Ω)) = k) := ⟨h⟩
      rw [Real.iInf_of_isEmpty]
  · exact Real.iInf_nonneg hnn

private lemma mem_seg {a b z : Plane} (hz : z ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z 0 = a 0 + t * (b 0 - a 0) ∧ z 1 = a 1 + t * (b 1 - a 1) := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hz
  refine ⟨t, h0, h1, ?_, ?_⟩ <;> simp [AffineMap.lineMap_apply] <;> ring

private lemma plane_ext {z w : Plane} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  ext i; fin_cases i <;> assumption

/-- The triangle with vertices `(0,0)`, `(1,0)`, `(0,1)`. -/
private def tri : List (ℚ × ℚ) := [(0, 0), (1, 0), (0, 1)]

private lemma tri_simple : IsSimplePolygon tri := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_range, tri, List.length] at hi
    interval_cases i <;>
    · ext z
      simp only [edge, vertexAt, tri, List.length, mem_inter_iff, mem_singleton_iff]
      norm_num [vertexAux]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨s, hs0, hs1, hx1, hy1⟩ := mem_seg h1
        obtain ⟨t, ht0, ht1, hx2, hy2⟩ := mem_seg h2
        simp [ratPoint] at hx1 hy1 hx2 hy2 ⊢
        apply plane_ext <;> simp <;> nlinarith
      · rintro rfl
        exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  · intro i hi j hj hij h1 h2
    simp only [Finset.mem_range, tri, List.length] at hi hj
    exfalso
    interval_cases i <;> interval_cases j <;> simp_all [tri]

/-- The triangle as a rational polygonal domain without holes. -/
private def triDomain : RationalPolygonalDomain where
  outer := tri
  holes := []
  outer_simple := tri_simple
  holes_simple := by simp
  holes_inside := by simp
  holes_disjoint := by simp

theorem solution :
    ∃ (P : RationalPolygonalDomain) (k : ℕ) (ε : ℚ),
      1 ≤ k ∧ 0 < ε ∧
      area (P.toSet : Set (EuclideanSpace ℝ (Fin 2))) *
        dirichletEigenvalue (P.toSet : Set (EuclideanSpace ℝ (Fin 2))) k <
      4 * Real.pi * (k : ℝ) - (ε : ℝ) := by
  refine ⟨triDomain, 1, 1, le_rfl, one_pos, ?_⟩
  rw [eig_zero _ 1 le_rfl, mul_zero]
  have := Real.pi_gt_three
  push_cast
  linarith
