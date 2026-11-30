-- Prove2me | solution 1 for SubdetDiameter.Gauss.normalCone_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:51:53.029157+00:00
-- url     : https://prove2.me/submissions/e3c56717-0255-46b8-8a1d-7fbf928e2e85

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace SubdetDiameter.Gauss.Aux_normalCone_cover
theorem hpoly_isClosed {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    IsClosed (Hirsch.Hpoly a b) := by
  have : Hirsch.Hpoly a b = ⋂ i, {x : EuclideanSpace ℝ (Fin n) | ⟪a i, x⟫ ≤ b i} := by
    ext x; simp [Hirsch.Hpoly]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id)
    continuous_const
end SubdetDiameter.Gauss.Aux_normalCone_cover
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hne : (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b).Nonempty)
    (c : EuclideanSpace ℝ (Fin n)) :
    ∃ v ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
      c ∈ FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v := by
  set P := Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b with hP
  have hcpt : IsCompact P := Metric.isCompact_of_isClosed_isBounded
    (SubdetDiameter.Gauss.Aux_normalCone_cover.hpoly_isClosed _ _) hbdd
  set l : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ c with hl
  obtain ⟨z, hzP, hz⟩ := hcpt.exists_isMaxOn hne l.continuous.continuousOn
  have hexp : IsExposed ℝ P {y ∈ P | ∀ w ∈ P, l w ≤ l y} := fun _ => ⟨l, rfl⟩
  have hFne : ({y ∈ P | ∀ w ∈ P, l w ≤ l y} : Set _).Nonempty := ⟨z, hzP, fun w hw => hz hw⟩
  obtain ⟨v, hv⟩ := (hexp.isCompact hcpt).extremePoints_nonempty hFne
  refine ⟨v, hexp.isExtreme.extremePoints_subset_extremePoints hv, ?_⟩
  intro y hy
  have h1 := hv.1.2 y hy
  simp only [hl, innerSL_apply_apply] at h1
  rw [inner_sub_right]
  linarith
