-- Prove2me | solution 1 for OAI.ThreeManifold.PassageDynamics.reflected_closed_equations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-16T01:43:52.639974+00:00
-- url     : https://prove2.me/submissions/c011540c-3eb0-419f-bca4-1d3ed385fef2

-- Generated from openai/math@1581d4c lean/OAI/Geometry/ConjugatePoints/Passages.lean:L848-L872
-- (upload_full_project.md Phase 4): solution for node OAI.ThreeManifold.PassageDynamics.reflected_closed_equations. The node keeps its source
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
import Theorems.hex_bb.hex_1d.Thm_OAI_ThreeManifold_PassageDynamics_scalar_reflection_germ

-- ---- from OAI.Geometry.ConjugatePoints.Passages ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
private theorem ite_eq_left.{u} {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t e : α} : (ite c t e) = t := @if_pos c h hc α t e
private theorem ite_eq_right.{u} {c : Prop} {h : Decidable c} (hc : ¬c) {α : Sort u} {t e : α} : (ite c t e) = e := @if_neg c h hc α t e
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

lemma reflectEven_germ_center {f : ℝ → ℝ} {c : ℝ}
    (he : (fun s => f (2*c-s)) =ᶠ[nhds c] f) : reflectEven c f =ᶠ[nhds c] f := by
  filter_upwards [he] with s hs
  simp only [reflectEven]
  split_ifs <;> first | rfl | assumption
lemma reflectOdd_germ_center {f : ℝ → ℝ} {c : ℝ}
    (he : (fun s => -f (2*c-s)) =ᶠ[nhds c] f) : reflectOdd c f =ᶠ[nhds c] f := by
  filter_upwards [he] with s hs
  simp only [reflectOdd]
  split_ifs <;> first | rfl | assumption

lemma reflectEven_germ_left (f : ℝ → ℝ) {c s : ℝ} (hs : s < c) :
    reflectEven c f =ᶠ[nhds s] f := by
  filter_upwards [eventually_lt_nhds hs] with r hr
  exact ite_eq_left hr.le
lemma reflectOdd_germ_left (f : ℝ → ℝ) {c s : ℝ} (hs : s < c) :
    reflectOdd c f =ᶠ[nhds s] f := by
  filter_upwards [eventually_lt_nhds hs] with r hr
  exact ite_eq_left hr.le
lemma reflectEven_germ_right (f : ℝ → ℝ) {c s : ℝ} (hs : c < s) :
    reflectEven c f =ᶠ[nhds s] (fun r => f (2*c-r)) := by
  filter_upwards [eventually_gt_nhds hs] with r hr
  exact ite_eq_right (not_le.mpr hr)
lemma reflectOdd_germ_right (f : ℝ → ℝ) {c s : ℝ} (hs : c < s) :
    reflectOdd c f =ᶠ[nhds s] (fun r => -f (2*c-r)) := by
  filter_upwards [eventually_gt_nhds hs] with r hr
  exact ite_eq_right (not_le.mpr hr)

lemma reflected_closed_equations {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {t v : ℝ → ℝ}
    {a b c : ℝ} (hc : c ∈ Ioo a b)
    (ht : ∀ s ∈ Icc a b, HasDerivAt t (v s) s)
    (hv : ∀ s ∈ Icc a b, HasDerivAt v (-F (t s)/2) s) (hvc : v c = 0) :
    ∀ s ∈ Icc a (2*c-a),
      HasDerivAt (reflectEven c t) (reflectOdd c v s) s ∧
      HasDerivAt (reflectOdd c v) (-F (reflectEven c t s)/2) s := by
  have hcg := scalar_reflection_germ hF isOpen_Ioo hc
    (fun s hs => ht s (Ioo_subset_Icc_self hs)) (fun s hs => hv s (Ioo_subset_Icc_self hs)) hvc
  intro s hs
  rcases lt_trichotomy s c with hsc | hsc | hcs
  · have hsU : s ∈ Icc a b := ⟨hs.1,hsc.le.trans hc.2.le⟩
    simp only [reflectOdd,reflectEven,ite_eq_left hsc.le]
    exact ⟨(ht s hsU).congr_of_eventuallyEq (reflectEven_germ_left t hsc),
      (hv s hsU).congr_of_eventuallyEq (reflectOdd_germ_left v hsc)⟩
  · subst s
    simp only [reflectOdd,reflectEven,ite_eq_left le_rfl]
    exact ⟨(ht c (Ioo_subset_Icc_self hc)).congr_of_eventuallyEq (reflectEven_germ_center hcg.1),
      (hv c (Ioo_subset_Icc_self hc)).congr_of_eventuallyEq (reflectOdd_germ_center hcg.2)⟩
  · have hrU : 2*c-s ∈ Icc a b := ⟨by linarith [hs.2],by linarith [hc.2]⟩
    have ht' := (ht _ hrU).comp s ((hasDerivAt_id s).const_sub (2*c))
    have hv' := ((hv _ hrU).comp s ((hasDerivAt_id s).const_sub (2*c))).neg
    constructor
    · convert ht'.congr_of_eventuallyEq (reflectEven_germ_right t hcs) using 1 <;> first | rfl | simp [reflectOdd,not_le.mpr hcs]
    · convert hv'.congr_of_eventuallyEq (reflectOdd_germ_right v hcs) using 1 <;> first | rfl | simp [reflectEven,not_le.mpr hcs]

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
open OAI OAI.ThreeManifold OAI.ThreeManifold.PassageDynamics
open Set Filter Topology
open scoped ContDiff


theorem solution : type_of% @_root_.OAI.ThreeManifold.PassageDynamics.reflected_closed_equations := @_root_.OAI.ThreeManifold.PassageDynamics.reflected_closed_equations
