-- Prove2me | solution 1 for KleeWalkup67.FiveStep.ncard_extremePoints_faceOf_row
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:05:57.466381+00:00
-- url     : https://prove2.me/submissions/5700b910-4a8f-496e-aedf-58cf6b357eac

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_fd.hex_35.Thm_KleeWalkup67_FiveStep_dim_faceOf_eq_one
import Theorems.hex_e5.hex_76.Thm_KleeWalkup67_FiveStep_extremePoints_faceOf_subset
import Theorems.hex_5b.hex_8d.Thm_KleeWalkup67_FiveStep_ncard_extremePoints_of_dim_one

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

lemma convex_Hpoly_aux {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    Convex ℝ (Hirsch.Hpoly a b) := by
  intro x hx y hy s t hs ht hst i
  have hxi : ⟪a i, x⟫ ≤ b i := hx i
  have hyi : ⟪a i, y⟫ ≤ b i := hy i
  have hcalc : ⟪a i, s • x + t • y⟫ = s * ⟪a i, x⟫ + t * ⟪a i, y⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  rw [hcalc]
  have h1 : s * ⟪a i, x⟫ ≤ s * b i := mul_le_mul_of_nonneg_left hxi hs
  have h2 : t * ⟪a i, y⟫ ≤ t * b i := mul_le_mul_of_nonneg_left hyi ht
  have h3 : s * b i + t * b i = b i := by
    have : s * b i + t * b i = (s + t) * b i := by ring
    rw [this, hst, one_mul]
  linarith

lemma isClosed_Hpoly_aux {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    IsClosed (Hirsch.Hpoly a b) := by
  have hset : Hirsch.Hpoly a b = ⋂ i, {x | ⟪a i, x⟫ ≤ b i} := by
    ext x
    simp [Hirsch.Hpoly, Set.mem_iInter]
  rw [hset]
  exact isClosed_iInter (fun i => isClosed_le (by fun_prop) continuous_const)

lemma convex_faceOf_aux {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : Convex ℝ (faceOf a b I) := by
  intro x hx y hy s t hs ht hst
  refine ⟨convex_Hpoly_aux a b hx.1 hy.1 hs ht hst, ?_⟩
  intro i hi
  have hx' : ⟪a i, x⟫ = b i := hx.2 i hi
  have hy' : ⟪a i, y⟫ = b i := hy.2 i hi
  rw [inner_add_right, inner_smul_right, inner_smul_right, hx', hy']
  linear_combination (b i) * hst

lemma isClosed_faceOf_aux {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : IsClosed (faceOf a b I) := by
  have hset : faceOf a b I = Hirsch.Hpoly a b ∩ ⋂ i ∈ I, {x | ⟪a i, x⟫ = b i} := by
    ext x
    simp [faceOf, Set.mem_iInter]
  rw [hset]
  refine IsClosed.inter (isClosed_Hpoly_aux a b) ?_
  exact isClosed_biInter (fun i _ => isClosed_eq (by fun_prop) continuous_const)

/-- **Each edge of a bounded 2-dimensional facet presentation has exactly two vertices,
and they are vertices of the polyhedron.** -/
theorem ncard_extremePoints_faceOf_row_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) (i : Fin n) :
    (Set.extremePoints ℝ (faceOf c e {i})).ncard = 2 ∧
      Set.extremePoints ℝ (faceOf c e {i}) ⊆ Set.extremePoints ℝ (Hirsch.Hpoly c e) := by
  refine ⟨?_, ?_⟩
  · refine ncard_extremePoints_of_dim_one (faceOf c e {i}) ?_ ?_ ?_ ?_
    · exact convex_faceOf_aux c e {i}
    · exact isClosed_faceOf_aux c e {i}
    · exact hb.subset (fun x hx => hx.1)
    · exact dim_faceOf_eq_one c e hf i
  · exact extremePoints_faceOf_subset c e {i}

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **Each edge of a bounded 2-dimensional facet presentation has exactly two
vertices, and they are vertices of the polyhedron.**  For a bounded facet
presentation `c, e` in `ℝ²`, the extreme points of the row face `faceOf c e {i}` are
exactly two, and they are extreme points of `Hpoly c e`. -/
theorem solution {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : KleeWalkup67.FiveStep.IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) (i : Fin n) :
    (Set.extremePoints ℝ (KleeWalkup67.FiveStep.faceOf c e {i})).ncard = 2 ∧
      Set.extremePoints ℝ (KleeWalkup67.FiveStep.faceOf c e {i})
        ⊆ Set.extremePoints ℝ (Hirsch.Hpoly c e) :=
  ncard_extremePoints_faceOf_row_aux c e hf hb i