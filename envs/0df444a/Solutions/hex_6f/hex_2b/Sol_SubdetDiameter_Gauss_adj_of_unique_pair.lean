-- Prove2me | solution 1 for SubdetDiameter.Gauss.adj_of_unique_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:46:49.456743+00:00
-- url     : https://prove2.me/submissions/c2025b23-8c28-4141-8c2e-a29083bc3700

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace SubdetDiameter.Gauss.Aux_adj_of_unique_pair
theorem hpoly_isClosed {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    IsClosed (Hirsch.Hpoly a b) := by
  have : Hirsch.Hpoly a b = ⋂ i, {x : EuclideanSpace ℝ (Fin n) | ⟪a i, x⟫ ≤ b i} := by
    ext x; simp [Hirsch.Hpoly]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id)
    continuous_const
theorem hpoly_convex {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    Convex ℝ (Hirsch.Hpoly a b) := by
  intro x hx y hy s t hs ht hst i
  have h1 := hx i
  have h2 := hy i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e : b i = s * b i + t * b i := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]
end SubdetDiameter.Gauss.Aux_adj_of_unique_pair
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (v w : EuclideanSpace ℝ (Fin n))
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hw : w ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hvw : v ≠ w) (c : EuclideanSpace ℝ (Fin n))
    (hcv : c ∈ FirstOrderOpt.ConvexTheory.normalCone
      (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v)
    (hcw : c ∈ FirstOrderOpt.ConvexTheory.normalCone
      (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) w)
    (huniq : ∀ z ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
      c ∈ FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) z → z = v ∨ z = w) :
    Hirsch.Adj (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v w := by
  set P := Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b with hP
  have hcpt : IsCompact P := Metric.isCompact_of_isClosed_isBounded
    (SubdetDiameter.Gauss.Aux_adj_of_unique_pair.hpoly_isClosed _ _) hbdd
  have hconv : Convex ℝ P := SubdetDiameter.Gauss.Aux_adj_of_unique_pair.hpoly_convex _ _
  set l : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ c with hl
  set F : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ P | ∀ z ∈ P, l z ≤ l y} with hF
  have hexp : IsExposed ℝ P F := fun _ => ⟨l, rfl⟩
  have hmax : ∀ x ∈ P, c ∈ FirstOrderOpt.ConvexTheory.normalCone P x → x ∈ F := by
    intro x hx hc
    refine ⟨hx, fun z hz => ?_⟩
    have := hc z hz
    simp only [hl, innerSL_apply_apply]
    rw [inner_sub_right] at this
    linarith
  have hvF : v ∈ F := hmax v hv.1 hcv
  have hwF : w ∈ F := hmax w hw.1 hcw
  have hFconv : Convex ℝ F := hexp.convex hconv
  have hFcpt : IsCompact F := hexp.isCompact hcpt
  have hseg : segment ℝ v w ⊆ F := hFconv.segment_subset hvF hwF
  have hext : Set.extremePoints ℝ F ⊆ ({v, w} : Set _) := by
    intro z hz
    have hzP : z ∈ Set.extremePoints ℝ P := hexp.isExtreme.extremePoints_subset_extremePoints hz
    have hzF : z ∈ F := hz.1
    have hcz : c ∈ FirstOrderOpt.ConvexTheory.normalCone P z := by
      intro y hy
      have h1 := hzF.2 y hy
      simp only [hl, innerSL_apply_apply] at h1
      rw [inner_sub_right]
      linarith
    rcases huniq z hzP hcz with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hFseg : F ⊆ segment ℝ v w := by
    rw [← closure_convexHull_extremePoints hFcpt hFconv]
    have hcl : IsClosed (segment ℝ v w) := by
      rw [← convexHull_pair]
      exact Set.Finite.isClosed_convexHull (𝕜 := ℝ) (Set.toFinite _)
    refine closure_minimal ?_ hcl
    rw [← convexHull_pair]
    exact convexHull_mono hext
  have hFeq : F = segment ℝ v w := Set.Subset.antisymm hFseg hseg
  refine ⟨hvw, ?_⟩
  rw [← hFeq]
  exact hexp.isExtreme
