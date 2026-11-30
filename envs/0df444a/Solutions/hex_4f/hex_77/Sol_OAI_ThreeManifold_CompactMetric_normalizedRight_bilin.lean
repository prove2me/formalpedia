-- Prove2me | solution 1 for OAI.ThreeManifold.CompactMetric.normalizedRight_bilin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-16T01:48:53.916816+00:00
-- url     : https://prove2.me/submissions/f9382ca3-b672-4307-b8d0-215f73c71057

-- Generated from openai/math@1581d4c lean/OAI/Geometry/ConjugatePoints/Passages.lean:L1238-L1253
-- (upload_full_project.md Phase 4): solution for node OAI.ThreeManifold.CompactMetric.normalizedRight_bilin. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_93.hex_db.Def_ConjugatePoints
import Definitions.hex_4f.hex_9d.Def_OAI_Geometry_ConjugatePoints_Quotient
import Definitions.hex_88.hex_8b.Def_OAI_Geometry_ConjugatePoints_Gluing
import Definitions.hex_06.hex_29.Def_OAI_Geometry_ConjugatePoints_Metric
import Definitions.hex_54.hex_c1.Def_OAI_Geometry_ConjugatePoints_Cometric
import Definitions.hex_9d.hex_20.Def_OAI_Geometry_ConjugatePoints_Neck
import Definitions.hex_9b.hex_5b.Def_OAI_Geometry_ConjugatePoints_Coordinates
import Definitions.hex_18.hex_66.Def_OAI_Geometry_ConjugatePoints_Returning
import Definitions.hex_35.hex_f4.Def_OAI_Geometry_ConjugatePoints_Index
import Definitions.hex_b0.hex_c4.Def_OAI_Geometry_ConjugatePoints_CompactMetric
import Definitions.hex_3b.hex_ad.Def_OAI_Geometry_ConjugatePoints_Curvature
import Definitions.hex_b1.hex_4e.Def_OAI_Geometry_ConjugatePoints_Geodesics
import Definitions.hex_41.hex_69.Def_OAI_Geometry_ConjugatePoints_Continuation
import Definitions.hex_d6.hex_e9.Def_OAI_Geometry_ConjugatePoints_Distance
import Definitions.hex_ec.hex_6b.Def_OAI_Geometry_ConjugatePoints_Convexity
import Definitions.hex_00.hex_f6.Def_OAI_Geometry_ConjugatePoints_FundamentalGroup
import Definitions.hex_02.hex_7a.Def_OAI_Geometry_ConjugatePoints_Passages

-- ---- from OAI.Geometry.ConjugatePoints.Neck ----
namespace OAI

noncomputable section

/-!
# Tensor identities and the local and torus neck metrics.
-/

open Set Manifold Bundle Filter Topology
open scoped ContDiff

namespace ThreeManifold.Tensor
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

end ThreeManifold.Tensor

namespace ThreeManifold.Neck
open Matrix
open scoped Matrix Matrix.Norms.Elementwise

lemma pairing_mulVec_left (A L : TMat) (u v : TVec) :
    pairing A (L *ᵥ u) v = pairing (Lᵀ * A) u v := by
  unfold pairing
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose]

lemma pairing_mulVec_right (A L : TMat) (u v : TVec) :
    pairing A u (L *ᵥ v) = pairing (A * L) u v := by
  simp only [pairing, Matrix.mulVec_mulVec]

end ThreeManifold.Neck

open Set Filter
open scoped Topology ContDiff

namespace ThreeManifold.Cometric
open Matrix
open scoped Matrix.Norms.Elementwise

lemma frame_inverse (δ : ℝ) : C₂ δ * T₂ δ = 1 ∧ T₂ δ * C₂ δ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [T₂, C₂, Matrix.mul_apply, Fin.sum_univ_two]

attribute [fun_prop] χ_deriv_smooth χ_deriv2_smooth

end ThreeManifold.Cometric

namespace ThreeManifold.LocalNeck

section
open Manifold Bundle Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

open Cometric Neck

lemma Q_formula_of_ne {δ t : ℝ} (h1 : d₁ δ t ≠ 0) (h2 : d₂ δ t ≠ 0) :
    Q δ t = !![1 / d₁ δ t, -shear δ t / d₁ δ t;
      -shear δ t / d₁ δ t, 1 / d₂ δ t + shear δ t ^ 2 / d₁ δ t] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp; ring

end

open Manifold Bundle Set Filter Cometric Neck Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

end ThreeManifold.LocalNeck

namespace ThreeManifold.TorusNeck

section
open Set Filter Topology Manifold Bundle
open scoped ContDiff Matrix.Norms.Elementwise
open LocalNeck QuotientConstruction

open Cometric Neck
end

open Set Filter Manifold Bundle Neck Cometric LocalNeck Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

end ThreeManifold.TorusNeck

end

end OAI

-- ---- from OAI.Geometry.ConjugatePoints.Passages ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

noncomputable section

/-!
# Passage supports, extension, and compact metric estimates.
-/

section
open Set Filter Topology Bundle Manifold IsManifold
open scoped ContDiff
namespace ThreeManifold.TwoGluing
variable {X Y : Type} [TopologicalSpace X] (O : TopologicalSpace.Opens X) (e : O ≃ₜ O)
end ThreeManifold.TwoGluing
namespace ThreeManifold.CompactMetric

section
open MetricConstruction CylinderConstruction GluedConstruction
end

section
open MetricConstruction CylinderConstruction GluedConstruction RiemannianCoordinates
attribute [local instance] OAI.ThreeManifold.CompactMetric.instChartedSpaceE3Cylinder_2
attribute [local instance] OAI.ThreeManifold.CompactMetric.instIsManifoldRealE3I3SomeENatTopCylinder_2
end

open MetricConstruction CylinderConstruction GluedConstruction
end ThreeManifold.CompactMetric

namespace ThreeManifold.CylinderConstruction

section
open QuotientConstruction

end

attribute [local instance] OAI.ThreeManifold.CylinderConstruction.instChartedSpaceE3Cylinder_1
attribute [local instance] OAI.ThreeManifold.CylinderConstruction.instIsManifoldRealE3I3SomeENatTopCylinder_1
end ThreeManifold.CylinderConstruction
end

section
open Set Filter Topology Bundle Manifold IsManifold Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace ThreeManifold.CompactMetric
open MetricConstruction CylinderConstruction RiemannianCoordinates Cometric Neck

lemma ell_sq_eq_inv {δ t : ℝ} (hδ : δ ∈ Ioc 0 (1/2)) (ht : -1/4 < t) :
    (Collar.ell δ t)^2 = 1 / d₁ δ t := by
  have hd : d₁ δ t ≠ 0 := (Collar.denom_pos ⟨hδ.1.le,hδ.2⟩ (by linarith : -1 ≤ t)).ne'
  exact (eq_div_iff hd).mpr (Collar.squared_end_constant ⟨hδ.1.le,hδ.2⟩ ht)
lemma normalizedNeck_bilin {δ : ℝ} (hδ : δ ∈ Ioc 0 (1/2)) {x : E3}
    (hx : x 0 ∈ Ioo (-1/4:ℝ) (5/4)) (u v : E3) :
    (normalizedNeck hδ).inner x u v = Neck.metric (Q δ (x 0)) (splitVector u) (splitVector v) := by
  have ht2 : -1/4 < 1-x 0 := by linarith [hx.2]
  have h1 : d₁ δ (x 0) ≠ 0 := (Collar.denom_pos ⟨hδ.1.le,hδ.2⟩ (by linarith [hx.1] : -1 ≤ x 0)).ne'
  have h2 : d₂ δ (x 0) ≠ 0 := (Collar.denom_pos ⟨hδ.1.le,hδ.2⟩ (by linarith [hx.2] : -1 ≤ 1-x 0)).ne'
  rw [normalizedNeck_apply,ell_sq_eq_inv hδ hx.1,ell_sq_eq_inv hδ ht2,
    LocalNeck.Q_formula_of_ne h1 h2]
  simp only [Neck.metric,splitVector,Neck.pairing,dotProduct,Matrix.mulVec,Fin.sum_univ_two,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,d₂,d₁,shear]
  ring
end ThreeManifold.CompactMetric
end

section
open Set Filter Topology Bundle Manifold IsManifold
open scoped ContDiff
namespace ThreeManifold.RiemannianCoordinates.LocalMetricIsometry
variable {M N : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N]
variable {g : SmoothMetric M} {h : SmoothMetric N} {f : M → N}
  (P : LocalMetricIsometry g h f)
end ThreeManifold.RiemannianCoordinates.LocalMetricIsometry

namespace ThreeManifold.RiemannianCoordinates
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
end ThreeManifold.RiemannianCoordinates

namespace ThreeManifold.CompactMetric
open MetricConstruction CylinderConstruction GluedConstruction RiemannianCoordinates
attribute [local instance] OAI.ThreeManifold.CompactMetric.instChartedSpaceE3Cylinder_3
attribute [local instance] OAI.ThreeManifold.CompactMetric.instIsManifoldRealE3I3SomeENatTopCylinder_3
end ThreeManifold.CompactMetric
end

section
open Set Filter Topology
namespace ThreeManifold.FinitePassage

end ThreeManifold.FinitePassage
end

section
open Set Filter Topology Bundle Manifold IsManifold
open scoped ContDiff
namespace ThreeManifold.CompactMetric
open MetricConstruction CylinderConstruction GluedConstruction RiemannianCoordinates
attribute [local instance] OAI.ThreeManifold.CompactMetric.instChartedSpaceE3Cylinder_4
attribute [local instance] OAI.ThreeManifold.CompactMetric.instIsManifoldRealE3I3SomeENatTopCylinder_4
end ThreeManifold.CompactMetric
end

section
open Set Filter Topology
open scoped ContDiff
namespace ThreeManifold.PassageDynamics

end ThreeManifold.PassageDynamics

namespace ThreeManifold.SupportExtension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end ThreeManifold.SupportExtension
end

section
open Set Filter Topology Bundle Manifold IsManifold Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace ThreeManifold.CompactMetric

section
open RiemannianCoordinates Cometric Neck LocalNeck
end

section
open RiemannianCoordinates Cometric Neck LocalNeck ReturningPassage
end

section
open RiemannianCoordinates MetricConstruction Cometric Neck LocalNeck ReturningPassage

lemma fromRight_apply (δ : ℝ) (y : E3) : fromRight δ y = ![1-y 0,δ^2*y 1+y 2,y 1] := by
  ext i; fin_cases i <;> simp [fromRight,fromRightLinear]; ring
lemma right_inverse_formula (δ t : ℝ) :
    metricInverse true δ t = (T₂ δ)ᵀ * Q δ (1-t) * T₂ δ := by
  unfold metricInverse coordinateCometric
  simp only [ite_true, PEnd, Q, Matrix.mul_inv_rev,← Matrix.transpose_nonsing_inv]
  have hc : (C₂ δ)⁻¹ = T₂ δ := Matrix.inv_eq_right_inv (frame_inverse δ).1
  rw [hc,Matrix.mul_assoc]

lemma right_frame_pairing (δ : ℝ) (Q : TMat) (u v : E3) :
    metric Q (splitVector (fromRightLinear δ u)) (splitVector (fromRightLinear δ v)) =
      metric ((T₂ δ)ᵀ * Q * T₂ δ) (splitVector u) (splitVector v) := by
  have hu : (splitVector (fromRightLinear δ u)).2 = T₂ δ *ᵥ (splitVector u).2 := by
    ext i; fin_cases i <;> simp [splitVector,fromRightLinear,T₂,Matrix.mulVec]
  have hv : (splitVector (fromRightLinear δ v)).2 = T₂ δ *ᵥ (splitVector v).2 := by
    ext i; fin_cases i <;> simp [splitVector,fromRightLinear,T₂,Matrix.mulVec]
  unfold metric
  rw [hu,hv,pairing_mulVec_left,pairing_mulVec_right]
  change (-u 0)*(-v 0) + _ = u 0*v 0 + _
  rw [neg_mul_neg]

lemma normalizedRight_bilin {δ : ℝ} (hδ : δ ∈ Ioc 0 (1/2)) {x : E3}
    (hx : x 0 ∈ Ioo (-1/4:ℝ) (5/4)) (u v : E3) :
    (normalizedRight hδ).inner x u v =
      metric (metricInverse true δ (x 0)) (splitVector u) (splitVector v) := by
  change (normalizedNeck hδ).inner (fromRight δ x)
    (mfderiv I3 I3 (fromRight δ) x u) (mfderiv I3 I3 (fromRight δ) x v) = _
  rw [fromRight_deriv]
  have hx' : fromRight δ x 0 ∈ Ioo (-1/4:ℝ) (5/4) := by
    rw [fromRight_apply]
    change 1-x 0 ∈ Ioo (-1/4:ℝ) (5/4)
    constructor <;> linarith [hx.1,hx.2]
  change (normalizedNeck hδ).inner (fromRight δ x) (show E3 from fromRightLinear δ u)
    (show E3 from fromRightLinear δ v) = _
  rw [normalizedNeck_bilin hδ hx',fromRight_apply]
  change metric (Q δ (1-x 0)) (splitVector (fromRightLinear δ u)) (splitVector (fromRightLinear δ v)) = _
  rw [right_frame_pairing,right_inverse_formula]

end

open RiemannianCoordinates Cometric Neck LocalNeck ReturningPassage
end ThreeManifold.CompactMetric
end

section
open Set Filter Topology Bundle Manifold IsManifold Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
namespace ThreeManifold.CompactMetric
open RiemannianCoordinates Cometric Neck LocalNeck ReturningPassage Turning ReturningCoefficients

end ThreeManifold.CompactMetric
end

open Set Filter Topology Bundle Manifold IsManifold Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
namespace ThreeManifold.CompactMetric
open RiemannianCoordinates Cometric Neck LocalNeck ReturningPassage Turning ReturningCoefficients
end ThreeManifold.CompactMetric

end

end OAI

-- ---- platform node ----
open OAI OAI.ThreeManifold OAI.ThreeManifold.CompactMetric
open Set Filter Topology Bundle Manifold IsManifold Matrix
open scoped ContDiff Matrix.Norms.Elementwise
open RiemannianCoordinates MetricConstruction Cometric Neck LocalNeck ReturningPassage


theorem solution : type_of% @_root_.OAI.ThreeManifold.CompactMetric.normalizedRight_bilin := @_root_.OAI.ThreeManifold.CompactMetric.normalizedRight_bilin
