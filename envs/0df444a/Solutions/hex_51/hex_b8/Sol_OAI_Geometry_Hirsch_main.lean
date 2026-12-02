-- Prove2me | solution 1 for OAI.Geometry.Hirsch.main
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T20:47:56.140559+00:00
-- url     : https://prove2.me/submissions/ef281682-4279-4d7d-a867-2941c0a1ca1e

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_75.hex_ed.Def_OAIHirschPolytopes
import Definitions.hex_16.hex_f6.Def_OAIQ553HIB000
import Theorems.hex_ab.hex_fe.Thm_OAI_Geometry_Hirsch_capped

section
-- module Solutions.OAIQ553HI.Hirsch_Faces
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter Module
open scoped Topology

namespace OAI.Geometry.Hirsch

variable {Space : Type} [AddCommGroup Space] [Module ℝ Space]

namespace System

variable {Row : Type} (sys : System Space Row)

variable {sys} {first last point dir : Space} {rows : Set Row}

theorem isFace_locus (sys : System Space Row) (rows : Set Row) :
    IsFace sys.body (sys.locus rows) := by
  constructor
  · intro first hf last hl left right hleft hright hsum
    refine ⟨sys.convex_body hf.1 hl.1 hleft hright hsum, fun row hr => ?_⟩
    change sys.normal row _ = _
    rw [map_add, map_smul, map_smul, show sys.normal row first = _ from hf.2 hr,
      show sys.normal row last = _ from hl.2 hr, ← add_smul, hsum, one_smul]
  · refine ⟨fun _ hp => hp.1, fun _ hf _ hl _ hp hseg => ⟨hf, ?_⟩⟩
    exact hp.2.trans ((active_openSegment hf hl hseg).subset.trans inter_subset_left)

variable [Finite Row]

theorem face_eq_locus {face : Set Space} (hf : IsFace sys.body face) (hne : face.Nonempty) :
    ∃ point ∈ face, face = sys.locus (sys.active point) := by
  obtain ⟨point, hp, hmin⟩ := (measure fun point => (sys.active point).ncard).wf.has_min face hne
  refine ⟨point, hp, Subset.antisymm ?_ (locus_minimal hf.extreme hp)⟩
  intro last hl
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hm := hf.convex.midpoint_mem hp hl
  have he := active_openSegment (hf.extreme.subset hp) (hf.extreme.subset hl)
    (midpoint_mem_openSegment point last (𝕜 := ℝ))
  have hc : (sys.active point).ncard ≤ (sys.active (midpoint ℝ point last)).ncard :=
    Nat.le_of_not_gt (hmin _ hm)
  rw [he] at hc
  have eqn := Set.eq_of_subset_of_ncard_le inter_subset_left hc
  exact ⟨hf.extreme.subset hl, eqn.symm.subset.trans inter_subset_right⟩

end System
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Regular
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch.System

variable {Space Row : Type} [AddCommGroup Space] [Module ℝ Space]
variable (sys : System Space Row)

variable {sys} {point : Space} {rows : Set Row}

variable [Finite Row]

theorem finite_vertices (sys : System Space Row) : (sys.body.extremePoints ℝ).Finite := by
  apply (Set.toFinite (sys.active '' sys.body.extremePoints ℝ)).of_finite_image
  intro first hf last hl he
  have hd := sub_mem_directions (sys := sys) (first := first) Subset.rfl he.subset
  rw [(vertex_iff hf.1).mp hf] at hd
  exact sub_eq_zero.mp hd

theorem Regular.realize (reg : sys.Regular) (hp : point ∈ sys.body)
    (hr : rows ⊆ sys.active point) :
    ∃ other ∈ sys.body, sys.active other = rows := by
  classical
  obtain ⟨dir, hd⟩ := reg point hp fun row => if row ∈ rows then 0 else 1
  have hn : ∀ row ∈ sys.active point, 0 ≤ sys.normal row dir := by
    intro row hh
    rw [hd row hh]
    split <;> norm_num
  obtain ⟨scale, _, hf, he⟩ := step hp hn
  refine ⟨_, hf, he.trans ?_⟩
  ext row
  by_cases hh : row ∈ sys.active point
  · simp [hh, hd row hh]
  · simp [hh, mt (fun hm => hr hm) hh]

theorem Regular.injOn_wall (reg : sys.Regular) : InjOn sys.wall sys.used := by
  intro first hf last _ he
  obtain ⟨point, hp, hh⟩ := hf
  obtain ⟨other, ho, heq⟩ := reg.realize hp (singleton_subset_iff.mpr hh)
  have hm : other ∈ sys.wall last := he ▸ (show other ∈ sys.wall first from ⟨ho, heq.symm.subset⟩)
  exact (mem_singleton_iff.mp (heq ▸ hm.2 (mem_singleton last))).symm

variable [FiniteDimensional ℝ Space]

theorem Regular.rank (reg : sys.Regular) (hp : point ∈ sys.body)
    (hr : rows ⊆ sys.active point) :
    rows.ncard + finrank ℝ (sys.directions rows) = finrank ℝ Space := by
  classical
  let := Fintype.ofFinite rows
  have he := (sys.evaluation rows).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (reg.surjective hp hr), finrank_top, finrank_pi,
    fintypeCard_eq_ncard, ker_evaluation] at he
  exact he

theorem Regular.dim_locus (reg : sys.Regular) (hp : point ∈ sys.body)
    (hr : rows ⊆ sys.active point) :
    rows.ncard + dim (sys.locus rows) = finrank ℝ Space := by
  obtain ⟨other, ho, rfl⟩ := reg.realize hp hr
  rw [dim, vectorSpan_active ho]
  exact reg.rank ho Subset.rfl

theorem Regular.dim_body (reg : sys.Regular) (hne : sys.body.Nonempty) :
    dim sys.body = finrank ℝ Space := by
  obtain ⟨point, hp⟩ := hne
  simpa [locus] using reg.dim_locus hp (empty_subset _)

theorem Regular.vertex_card (reg : sys.Regular) (hp : point ∈ sys.body) :
    point ∈ sys.body.extremePoints ℝ ↔ (sys.active point).ncard = finrank ℝ Space := by
  have he := reg.rank hp Subset.rfl
  rw [vertex_iff hp, ← Submodule.finrank_eq_zero]
  omega

theorem Regular.facets_eq (reg : sys.Regular) :
    facets sys.body = sys.wall '' sys.used := by
  ext face
  constructor
  · rintro ⟨hf, hne, hd⟩
    obtain ⟨point, hp, he⟩ := face_eq_locus hf hne
    have hb := hf.extreme.subset hp
    have hc := reg.dim_locus hb Subset.rfl
    rw [reg.dim_body ⟨point, hb⟩, he] at hd
    obtain ⟨row, hr⟩ := ncard_eq_one.mp (show (sys.active point).ncard = 1 by omega)
    exact ⟨row, ⟨point, hb, hr.symm ▸ mem_singleton row⟩, by simp [he, hr, wall]⟩
  · rintro ⟨row, ⟨point, hp, hr⟩, rfl⟩
    have hh := singleton_subset_iff.mpr hr
    refine ⟨sys.isFace_locus _, ⟨point, hp, hh⟩, ?_⟩
    rw [reg.dim_body ⟨point, hp⟩]
    simpa [wall, Nat.add_comm] using reg.dim_locus hp hh

theorem Regular.facet_count (reg : sys.Regular) :
    (facets sys.body).ncard = sys.used.ncard := by
  rw [reg.facets_eq, reg.injOn_wall.ncard_image]

theorem Regular.simple (reg : sys.Regular) : Simple sys.body := by
  intro point hv
  have hs : sys.active point ⊆ sys.used := fun _ hr => ⟨point, hv.1, hr⟩
  have he : {face ∈ facets sys.body | point ∈ face} = sys.wall '' sys.active point := by
    rw [reg.facets_eq]
    ext face
    constructor
    · rintro ⟨⟨row, _, rfl⟩, _, hh⟩
      exact ⟨row, hh (mem_singleton row), rfl⟩
    · rintro ⟨row, hr, rfl⟩
      exact ⟨⟨row, hs hr, rfl⟩, hv.1, singleton_subset_iff.mpr hr⟩
  rw [he, (reg.injOn_wall.mono hs).ncard_image, (reg.vertex_card hv.1).mp hv,
    reg.dim_body ⟨point, hv.1⟩]

end OAI.Geometry.Hirsch.System
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Graph
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

variable {Space Row : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space]

omit [FiniteDimensional ℝ Space] in
theorem graph_mono (body : Set Space) {small large : ℕ} (hm : small ≤ large) :
    graph body small ≤ graph body large := by
  rintro _ _ ⟨hn, face, hf, hd, hx, hy⟩
  exact ⟨hn, face, hf, hd.trans hm, hx, hy⟩

theorem vertex_max {body : Set Space} (hc : IsCompact body) (hne : body.Nonempty)
    (obj : Space →ₗ[ℝ] ℝ) :
    ∃ vertex : Vertex body, ∀ point ∈ body, obj point ≤ obj vertex.val := by
  let lin := LinearMap.toContinuousLinearMap obj
  have he := ContinuousLinearMap.toExposed.isExposed (l := lin) (A := body)
  obtain ⟨point, hp, hm⟩ := hc.exists_isMaxOn hne lin.continuous.continuousOn
  obtain ⟨best, hb⟩ := (he.isCompact hc).extremePoints_nonempty ⟨point, hp, hm⟩
  exact ⟨⟨best, he.isExtreme.extremePoints_subset_extremePoints hb⟩, hb.1.2⟩

namespace System

variable {sys : System Space Row}

theorem compact_locus (hc : IsCompact sys.body) (rows : Set Row) :
    IsCompact (sys.locus rows) := by
  have he : sys.locus rows = sys.body ∩ ⋂ row ∈ rows, {p | sys.normal row p = sys.rhs row} := by
    ext point
    simp [locus, active, subset_def]
  rw [he]
  exact hc.inter_right (isClosed_iInter fun row => isClosed_iInter fun _ =>
    isClosed_eq (sys.normal row).continuous_of_finiteDimensional continuous_const)

variable [Finite Row]

theorem Regular.improving_edge (reg : sys.Regular) (hc : IsCompact sys.body)
    (obj : Space →ₗ[ℝ] ℝ) (start : Vertex sys.body) {target : Space}
    (ht : target ∈ sys.body) (hi : obj start.val < obj target) :
    ∃ finish, (graph sys.body 1).Adj start finish ∧ obj start.val < obj finish.val := by
  classical
  let rows := sys.active start.val
  let := Fintype.ofFinite rows
  choose dir hd using fun pivot : rows => reg start.val start.property.1
    (fun row => if row = pivot.val then sys.normal row (target - start.val) else 0)
  have he : ∑ pivot, dir pivot = target - start.val := by
    apply sub_eq_zero.mp
    have hz : (∑ pivot, dir pivot) - (target - start.val) ∈ sys.directions rows := by
      refine sys.mem_directions.mpr fun row hr => ?_
      rw [map_sub, map_sum, Finset.sum_eq_single (⟨row, hr⟩ : rows)]
      · simp [hd _ row hr]
      · intro other _ hn
        rw [hd _ row hr, ite_eq_right (fun eqn => hn (Subtype.ext eqn.symm))]
      · simp
    rw [show sys.directions rows = ⊥ from (vertex_iff start.property.1).mp start.property] at hz
    exact hz
  have hex : ∃ pivot, 0 < obj (dir pivot) := by
    by_contra! hn
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun pivot _ => hn pivot)
    rw [← map_sum, he, map_sub] at hh
    linarith
  obtain ⟨pivot, himp⟩ := hex
  have hn : ∀ row ∈ rows, 0 ≤ sys.normal row (dir pivot) := by
    intro row hr
    rw [hd pivot row hr]
    split
    · rw [map_sub, show sys.normal row start.val = _ from hr]
      exact sub_nonneg.mpr (ht row)
    · exact le_rfl
  obtain ⟨scale, hs, hp, ha⟩ := step start.property.1 hn
  let keep := rows \ {pivot.val}
  have hstart : start.val ∈ sys.locus keep := ⟨start.property.1, sdiff_subset⟩
  have hpoint : start.val + scale • dir pivot ∈ sys.locus keep := by
    refine ⟨hp, ?_⟩
    rw [ha]
    intro row hr
    exact ⟨hr.1, (hd pivot row hr.1).trans (ite_eq_right hr.2)⟩
  obtain ⟨best, hb⟩ := vertex_max (compact_locus hc keep) ⟨_, hpoint⟩ obj
  have hf := sys.isFace_locus keep
  let finish : Vertex sys.body := ⟨best.val, hf.extreme.extremePoints_subset_extremePoints best.property⟩
  have hlt : obj start.val < obj finish.val := by
    apply lt_of_lt_of_le _ (hb _ hpoint)
    rw [map_add, map_smul, smul_eq_mul]
    exact lt_add_of_pos_right _ (mul_pos hs himp)
  have hdim : dim (sys.locus keep) ≤ 1 := by
    have hh := reg.dim_locus start.property.1 hstart.2
    have hk : keep.ncard + 1 = rows.ncard := ncard_sdiff_singleton_add_one pivot.property
    have hv : rows.ncard = _ := (reg.vertex_card start.property.1).mp start.property
    omega
  exact ⟨finish, ⟨fun heq => hlt.ne (congrArg (fun v => obj v.val) heq),
    _, hf, hdim, hstart, best.property.1⟩, hlt⟩

theorem Regular.preconnected (reg : sys.Regular) (hc : IsCompact sys.body)
    {moves : ℕ} (hm : 1 ≤ moves) : (graph sys.body moves).Preconnected := by
  classical
  intro start target
  let rows := sys.active target.val
  let := Fintype.ofFinite rows
  let obj := -(∑ row : rows, sys.normal row)
  let reach := {v | (graph sys.body moves).Reachable start v}
  let : Finite (Vertex sys.body) := sys.finite_vertices.to_subtype
  obtain ⟨best, hb, hmax⟩ := exists_max_image reach (fun v => obj v.val) (toFinite reach)
    ⟨start, SimpleGraph.Reachable.refl _⟩
  have hle : obj target.val ≤ obj best.val := by
    by_contra! hn
    obtain ⟨next, hadj, hlt⟩ := reg.improving_edge hc obj best target.property.1 hn
    exact hlt.not_ge (hmax next (hb.trans ((graph_mono _ hm) hadj).reachable))
  have hh : ∀ row : rows, sys.normal row target.val ≤ sys.normal row best.val := by
    intro row
    rw [show sys.normal row target.val = _ from row.property]
    exact best.property.1 row
  have he : ∑ row : rows, sys.normal row target.val = ∑ row : rows, sys.normal row best.val :=
    le_antisymm (Finset.sum_le_sum (fun row _ => hh row))
      (by simpa [obj, LinearMap.sum_apply] using hle)
  have hsub : rows ⊆ sys.active best.val := by
    intro row hr
    have heq := (Finset.sum_eq_sum_iff_of_le (fun row _ => hh row)).mp he
      (⟨row, hr⟩ : rows) (Finset.mem_univ _)
    exact heq.symm.trans hr
  have hd := sub_mem_directions (sys := sys) (first := target.val) Subset.rfl hsub
  rw [(vertex_iff target.property.1).mp target.property] at hd
  have heq : target = best := Subtype.ext (sub_eq_zero.mp hd)
  rwa [heq]

end System
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Polytope
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Layer.instNonemptyPlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

attribute [instance] Polytope.group Polytope.moduleSpace Polytope.finiteDim Polytope.finiteRow

namespace Polytope

variable (poly : Polytope)

instance instFiniteV : Finite poly.V := poly.sys.finite_vertices.to_subtype

theorem connected (reg : poly.sys.Regular) {moves : ℕ} (hm : 1 ≤ moves) :
    (graph poly.body moves).Connected :=
  ⟨reg.preconnected poly.compact hm⟩

theorem dist_anti (reg : poly.sys.Regular) {small large : ℕ}
    (hs : 1 ≤ small) (hm : small ≤ large) (first last : poly.V) :
    poly.dist large first last ≤ poly.dist small first last := by
  obtain ⟨walk, hw⟩ := (poly.connected reg hs first last).exists_walk_length_eq_dist
  simpa [hw] using SimpleGraph.dist_le (walk.mapLe (graph_mono poly.body hm))

theorem adj_iff (reg : poly.sys.Regular) {moves : ℕ} {first last : poly.V} :
    (graph poly.body moves).Adj first last ↔ first ≠ last ∧
      finrank ℝ poly.Space ≤ (poly.sys.active first.val ∩ poly.sys.active last.val).ncard + moves := by
  let common := poly.sys.active first.val ∩ poly.sys.active last.val
  have hd := reg.dim_locus first.property.1 (show common ⊆ _ from inter_subset_left)
  change _ ↔ first ≠ last ∧ finrank ℝ poly.Space ≤ common.ncard + moves
  constructor
  · rintro ⟨hn, face, hf, hm, hx, hy⟩
    obtain ⟨point, hp, he⟩ := System.face_eq_locus hf ⟨_, hx⟩
    rw [he] at hx hy hm
    have hc := ncard_le_ncard (show poly.sys.active point ⊆ common from subset_inter hx.2 hy.2)
    have hk := reg.dim_locus (hf.extreme.subset hp) Subset.rfl
    exact ⟨hn, by omega⟩
  · rintro ⟨hn, hm⟩
    exact ⟨hn, poly.sys.locus common, poly.sys.isFace_locus _, by omega,
      ⟨first.property.1, inter_subset_left⟩, last.property.1, inter_subset_right⟩

theorem Objective.gap_extremes {poly : Polytope} (obj : poly.Objective) :
    obj.gap obj.high obj.low = 1 := by
  have hh := sub_pos.mpr obj.positive
  simp [gap, abs_of_pos hh, hh.ne']

end Polytope
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Product
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

theorem dist_projection {α β : Type} {outer : SimpleGraph α} {inner : SimpleGraph β}
    (proj : α → β) (hp : ∀ {u v}, outer.Adj u v → proj u = proj v ∨ inner.Adj (proj u) (proj v))
    {first last : α} (hr : outer.Reachable first last) :
    inner.dist (proj first) (proj last) ≤ outer.dist first last := by
  obtain ⟨walk, he⟩ := hr.exists_walk_length_eq_dist
  rw [← he]
  clear he hr
  induction walk with
  | nil => simp
  | @cons first next last hadj walk ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases hp hadj with he | he
    · rw [he]
      omega
    · have hh := he.reachable.dist_triangle_left (proj last)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr he] at hh
      omega

namespace Polytope

variable (left right : Polytope)

theorem product_regular (hl : left.sys.Regular) (hr : right.sys.Regular) :
    (left.product right).sys.Regular := by
  change (left.productSystem right).Regular
  intro point hp values
  rw [productBody] at hp
  obtain ⟨dl, hdl⟩ := hl _ hp.1 (values ∘ Sum.inl)
  obtain ⟨dr, hdr⟩ := hr _ hp.2 (values ∘ Sum.inr)
  refine ⟨(dl, dr), ?_⟩
  rintro (row | row) hh
  · exact hdl row hh
  · exact hdr row hh

theorem product_dimension (hl : left.sys.Regular) (hr : right.sys.Regular) :
    (left.product right).dimension = left.dimension + right.dimension := by
  unfold dimension
  rw [(left.product_regular right hl hr).dim_body (left.product right).nonempty,
    hl.dim_body left.nonempty, hr.dim_body right.nonempty]
  exact finrank_prod

private theorem sum_count {α β : Type} [Finite α] [Finite β] (rows : Set (α ⊕ β)) :
    rows.ncard = (Sum.inl ⁻¹' rows).ncard + (Sum.inr ⁻¹' rows).ncard := by
  have he : rows = Sum.inl '' (Sum.inl ⁻¹' rows) ∪ Sum.inr '' (Sum.inr ⁻¹' rows) := by
    ext (row | row) <;> simp
  nth_rw 1 [he]
  rw [ncard_union_eq disjoint_image_inl_image_inr, ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective]

theorem product_facetCount (hl : left.sys.Regular) (hr : right.sys.Regular) :
    (left.product right).facetCount = left.facetCount + right.facetCount := by
  unfold facetCount
  rw [(left.product_regular right hl hr).facet_count, hl.facet_count, hr.facet_count]
  change (left.productSystem right).used.ncard = _
  rw [sum_count]
  congr 2
  · ext row
    constructor
    · rintro ⟨point, hp, hh⟩
      exact ⟨point.1, (left.productBody right ▸ hp).1, hh⟩
    · rintro ⟨point, hp, hh⟩
      obtain ⟨other, ho⟩ := right.nonempty
      exact ⟨(point, other), (left.productBody right).symm ▸ ⟨hp, ho⟩, hh⟩
  · ext row
    constructor
    · rintro ⟨point, hp, hh⟩
      exact ⟨point.2, (left.productBody right ▸ hp).2, hh⟩
    · rintro ⟨point, hp, hh⟩
      obtain ⟨other, ho⟩ := left.nonempty
      exact ⟨(other, point), (left.productBody right).symm ▸ ⟨ho, hp⟩, hh⟩

theorem product_dist (hl : left.sys.Regular) (hr : right.sys.Regular)
    {moves : ℕ} (hm : 1 ≤ moves) (first last : (left.product right).V) :
    left.dist moves (left.project right first) (left.project right last) ≤
      (left.product right).dist moves first last := by
  have reg := left.product_regular right hl hr
  apply dist_projection (left.project right) _ ((left.product right).connected reg hm first last)
  intro src dst hadj
  by_cases he : left.project right src = left.project right dst
  · exact Or.inl he
  right
  refine (left.adj_iff hl).mpr ⟨he, ?_⟩
  have hh := (((left.product right).adj_iff reg).mp hadj).2
  change finrank ℝ (left.Space × right.Space) ≤
    ((left.productSystem right).active src.val ∩ (left.productSystem right).active dst.val).ncard +
      moves at hh
  rw [finrank_prod, sum_count] at hh
  change _ ≤ (left.sys.active src.val.1 ∩ left.sys.active dst.val.1).ncard +
    (right.sys.active src.val.2 ∩ right.sys.active dst.val.2).ncard + moves at hh
  have hv := ((left.product_vertices right).subset src.property).2
  have hd := (hr.vertex_card hv.1).mp hv
  have hc := ncard_le_ncard (inter_subset_left (s := right.sys.active src.val.2)
    (t := right.sys.active dst.val.2))
  change _ ≤ (left.sys.active src.val.1 ∩ left.sys.active dst.val.1).ncard + moves
  omega

end Polytope
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Padding
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

namespace Polygon

variable {count : ℕ}

theorem slope_inj : Function.Injective (slope (count := count)) := by
  intro first last he
  apply Fin.ext
  unfold slope at he
  exact_mod_cast (show (first.val : ℝ) = last.val by linarith)

theorem slope_ne_zero (idx : Fin count) : slope idx ≠ 0 := by
  intro he
  unfold slope at he
  have hh : 2 * idx.val = 1 := by exact_mod_cast (sub_eq_zero.mp he)
  omega

theorem intersection {point : ℝ × ℝ} {first last : Fin count} (hne : first ≠ last)
    (hf : some first ∈ (system count).active point)
    (hl : some last ∈ (system count).active point) :
    point.1 = slope first + slope last ∧ point.2 < cap count := by
  change point.2 - slope first * point.1 = -slope first ^ 2 at hf
  change point.2 - slope last * point.1 = -slope last ^ 2 at hl
  have he : (slope first - slope last) * (point.1 - (slope first + slope last)) = 0 := by
    linarith
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (sub_ne_zero.mpr (slope_inj.ne hne)))
  rw [hx] at hf
  exact ⟨hx, by nlinarith [sq_lt_cap first, sq_lt_cap last, sq_nonneg (slope first - slope last)]⟩

theorem regular : (system count).Regular := by
  intro point _ values
  by_cases hex : ∃ idx, some idx ∈ (system count).active point
  swap
  · refine ⟨(0, -values none), ?_⟩
    rintro (_ | idx) hh
    · exact neg_neg _
    · exact (hex ⟨idx, hh⟩).elim
  obtain ⟨first, hf⟩ := hex
  by_cases htwo : ∃ last ≠ first, some last ∈ (system count).active point
  swap
  · refine ⟨((-values none - values (some first)) / slope first, -values none), ?_⟩
    rintro (_ | idx) hh
    · exact neg_neg _
    · have he : idx = first := by by_contra hn; exact htwo ⟨idx, hn, hh⟩
      subst idx
      change -values none - slope first * ((_ - _) / _) = _
      rw [mul_div_cancel₀ _ (slope_ne_zero first)]
      ring
  obtain ⟨last, hne, hl⟩ := htwo
  obtain ⟨hx, hy⟩ := intersection hne hl hf
  let dx := (values (some first) - values (some last)) / (slope last - slope first)
  have hd : (slope last - slope first) * dx = values (some first) - values (some last) :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr (slope_inj.ne hne))
  refine ⟨(dx, values (some first) + slope first * dx), ?_⟩
  rintro (_ | idx) hh
  · exact (hy.ne (neg_inj.mp hh)).elim
  change values (some first) + slope first * dx - slope idx * dx = _
  by_cases he : idx = first
  · rw [he, add_sub_cancel_right]
  have hh' := (intersection he hh hf).1
  have heq : idx = last := slope_inj (by linarith)
  rw [heq]
  linarith

end Polygon

theorem polygon (sides : ℕ) (hs : 3 ≤ sides) :
    ∃ poly : Polytope, poly.sys.Regular ∧ poly.dimension = 2 ∧ poly.facetCount = sides := by
  let poly := Polygon.poly (sides - 1) (by omega)
  have reg : poly.sys.Regular := Polygon.regular
  refine ⟨poly, reg, ?_, ?_⟩
  · rw [Polytope.dimension, reg.dim_body poly.nonempty]
    change finrank ℝ (ℝ × ℝ) = 2
    simp
  · rw [Polytope.facetCount, reg.facet_count]
    change (Polygon.system (sides - 1)).used.ncard = _
    simp [Polygon.used, Nat.sub_add_cancel (show 1 ≤ sides by omega)]

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Asymptotics
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Layer.instNonemptyPlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

theorem eventually_power {exp : ℝ} (hp : 0 < exp) (bound : ℝ) :
    ∀ᶠ n : ℕ in atTop, bound ≤ (n : ℝ) ^ exp :=
  ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop bound)

theorem eventually_dominate {lo hi : ℝ} (hh : lo < hi) (factor : ℝ) :
    ∀ᶠ n : ℕ in atTop, factor * (n : ℝ) ^ lo ≤ (n : ℝ) ^ hi := by
  filter_upwards [eventually_power (sub_pos.mpr hh) factor, eventually_gt_atTop 0] with n hn hp
  calc
    _ ≤ (n : ℝ) ^ (hi - lo) * (n : ℝ) ^ lo := by gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]

theorem eventually_scale {base : ℕ} (hb : 2 ≤ base) (threshold : ℕ)
    {lo hi : ℝ} (hl : 0 < lo) (hh : lo < hi) :
    ∀ᶠ n : ℕ in atTop, ∃ height ≥ threshold,
      (n : ℝ) ^ lo ≤ (base ^ height : ℕ) ∧ (base ^ height : ℕ) ≤ (n : ℝ) ^ hi := by
  have hb' : 1 < (base : ℝ) := by exact_mod_cast hb
  filter_upwards [eventually_power hl ((base : ℝ) ^ threshold),
    eventually_dominate hh base] with n hn hd
  obtain ⟨height, hle, hlt⟩ := exists_nat_pow_near ((one_le_pow₀ hb'.le).trans hn) hb'
  refine ⟨height + 1, ?_, by simpa using hlt.le, ?_⟩
  · by_contra! he
    exact (hn.trans_lt hlt).not_ge (pow_le_pow_right₀ hb'.le he.le)
  · rw [Nat.cast_pow, pow_succ']
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hd

theorem accuracy_pos (stage : ℕ) : 0 < accuracy stage := by unfold accuracy; positivity

theorem accuracy_le_one (stage : ℕ) : accuracy stage ≤ 1 := by
  unfold accuracy
  apply (div_le_one (by positivity)).mpr
  linarith

theorem accuracy_anti : Antitone accuracy := by
  intro first last hh
  unfold accuracy
  gcongr

theorem exists_stage {eps : ℝ} (he : 0 < eps) (exp : ℝ) :
    ∃ stage : ℕ, accuracy stage ≤ eps ∧ exp ≤ stage := by
  obtain ⟨stage, hs⟩ := exists_nat_gt (max (1 / eps) exp)
  refine ⟨stage, ?_, (le_max_right _ _).trans hs.le⟩
  have hh := (div_le_iff₀ he).mp ((le_max_left _ _).trans hs.le)
  unfold accuracy
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem stage_of_cap (cap : CapLemma) (moves : ℕ → ℕ) (hm : ∀ n, 0 < moves n)
    (sub : Subpolynomial moves) (stage : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ ex, StageBound (moves n) n stage ex := by
  let eps := accuracy stage
  have he : 0 < eps := accuracy_pos stage
  have he' : eps ≤ 1 := accuracy_le_one stage
  let lo := 1 - eps / 2
  let hi := 1 - eps / 4
  let eta := eps / 8
  let degree := 2 * stage + 2
  have hl : 0 < lo := by unfold lo; linarith
  have hh : lo < hi := by unfold lo hi; linarith
  have ht : 0 < eta := by unfold eta; linarith
  have hu : eta < eps := by unfold eta; linarith
  have hb : hi * (1 + eta) < 1 := by unfold hi eta; nlinarith
  obtain ⟨base, hbase, gamma, hg, hseed⟩ := cap degree (by omega) eta ht (hu.trans_le he')
  obtain ⟨threshold, hseed⟩ := eventually_atTop.mp hseed
  filter_upwards [eventually_ge_atTop 6, eventually_scale hbase threshold hl hh,
    sub _ (mul_pos hl hg), eventually_dominate hb 2, eventually_dominate hu 3,
    eventually_power (half_pos he) 9] with n hn hex hmove hbudget hdim hgap
  obtain ⟨height, hheight, lower, upper⟩ := hex
  let scale := base ^ height
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (0 : ℝ) < n := by linarith
  have hs : (0 : ℝ) < scale := (Real.rpow_pos_of_pos hp _).trans_le lower
  have hsn : (scale : ℝ) ≤ n := by
    apply upper.trans
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show hi ≤ 1 by unfold hi; linarith)
  obtain ⟨poly, obj, reg, hd, hf, cost⟩ := hseed height hheight 1 le_rfl
  have hallow : moves n ≤ ⌊(scale : ℝ) ^ gamma⌋₊ := by
    apply Nat.le_floor
    rw [Real.rpow_mul hp.le] at hmove
    exact hmove.trans (Real.rpow_le_rpow (by positivity) lower hg.le)
  have hf' : 2 * poly.facetCount ≤ n := by
    rw [Real.rpow_mul hp.le, Real.rpow_one] at hbudget
    have hc := Real.rpow_le_rpow hs.le upper (show 0 ≤ 1 + eta by linarith)
    simp only [Nat.cast_one, one_mul] at hf
    change (poly.facetCount : ℝ) ≤ (scale : ℝ) ^ (1 + eta) at hf
    exact_mod_cast (show 2 * (poly.facetCount : ℝ) ≤ n by linarith)
  obtain ⟨pad, hreg, hpd, hpf⟩ := polygon (n - poly.facetCount) (by omega)
  refine ⟨⟨poly.product pad, poly.productObjective pad obj⟩,
    poly.product_regular pad reg hreg, ?_, ?_, ?_⟩
  · change (poly.product pad).facetCount = _
    rw [poly.product_facetCount pad reg hreg, hpf]
    omega
  · change ((poly.product pad).dimension : ℝ) ≤ (n : ℝ) ^ eps
    rw [poly.product_dimension pad reg hreg, hpd, Nat.cast_add, Nat.cast_ofNat]
    have hc := hd.trans (Real.rpow_le_rpow hs.le hsn ht.le)
    linarith [Real.one_le_rpow hn' ht.le]
  intro first last hsep
  let src := poly.project pad first
  let dst := poly.project pad last
  change (n : ℝ) ^ (eps - 1) ≤ obj.gap src dst at hsep
  have hsep' : 9 ≤ (scale : ℝ) * obj.gap src dst := by
    calc
      _ ≤ (n : ℝ) ^ (eps / 2) := hgap
      _ = (n : ℝ) ^ lo * (n : ℝ) ^ (eps - 1) := by
        rw [← Real.rpow_add hp]
        congr 1
        unfold lo
        ring
      _ ≤ _ := mul_le_mul lower hsep (by positivity) hs.le
  have hc := (cost src dst).2
  simp only [Nat.cast_one, one_mul] at hc
  have hpow : (stage : ℝ) ≤ lo * (degree - 1 : ℕ) := by
    have heq : degree - 1 = 2 * stage + 1 := by omega
    rw [heq]
    push_cast
    unfold lo
    nlinarith [Nat.cast_nonneg (α := ℝ) stage]
  calc
    _ ≤ (n : ℝ) ^ (lo * (degree - 1 : ℕ)) := Real.rpow_le_rpow_of_exponent_le hn' hpow
    _ ≤ (scale : ℝ) ^ (degree - 1) := by
      rw [Real.rpow_mul hp.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) lower _
    _ ≤ (scale : ℝ) ^ (degree - 1) * max 0 (scale * obj.gap src dst - 8) :=
      le_mul_of_one_le_right (by positivity) (le_max_of_le_right (by linarith))
    _ ≤ _ := hc.trans (Nat.cast_le.mpr ((poly.dist_anti reg (hm n) hallow src dst).trans
      (poly.product_dist pad reg hreg (hm n) first last)))

theorem main_of_cap (cap : CapLemma) : MainTheorem := by
  classical
  intro moves hm sub
  let good := fun n stage => ∃ ex, StageBound (moves n) n stage ex
  have hev : ∀ stage, ∀ᶠ n in atTop, good n stage := stage_of_cap cap moves hm sub
  let level := fun n => Nat.findGreatest (good n) n
  obtain ⟨_, defaultEx, _⟩ := (hev 0).exists
  let family := fun n => if hh : good n (level n) then hh.choose else defaultEx
  have hlevel : ∀ stage, ∀ᶠ n in atTop,
      stage ≤ level n ∧ StageBound (moves n) n (level n) (family n) := by
    intro stage
    filter_upwards [hev stage, eventually_ge_atTop stage] with n hn hle
    have hh : good n (level n) := Nat.findGreatest_spec hle hn
    exact ⟨Nat.le_findGreatest hle hn, by simpa [family, hh] using hh.choose_spec⟩
  have separated : ∀ alpha : ℝ, alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ first last : (family n).poly.V, (n : ℝ) ^ (-alpha) ≤ (family n).obj.gap first last →
        (n : ℝ) ^ exponent ≤ (family n).poly.dist (moves n) first last := by
    intro alpha ha exponent
    obtain ⟨stage, hs, he⟩ := exists_stage (sub_pos.mpr ha) exponent
    filter_upwards [hlevel stage, eventually_ge_atTop 1] with n hn hp first last hgap
    have hp' : (1 : ℝ) ≤ n := by exact_mod_cast hp
    have hh := (accuracy_anti hn.1).trans hs
    have hsep := (Real.rpow_le_rpow_of_exponent_le hp'
      (show accuracy (level n) - 1 ≤ -alpha by linarith)).trans hgap
    exact (Real.rpow_le_rpow_of_exponent_le hp' (he.trans (Nat.cast_le.mpr hn.1))).trans
      (hn.2.2.2.2 first last hsep)
  refine ⟨family, ?_, ?_, ?_, fun alpha _ ha => separated alpha ha⟩
  · filter_upwards [hlevel 0] with n hn
    exact ⟨hn.2.1.simple, (family n).poly.connected hn.2.1 le_rfl, hn.2.2.1⟩
  · intro eps he
    obtain ⟨stage, hs, _⟩ := exists_stage he 0
    filter_upwards [hlevel stage, eventually_ge_atTop 1] with n hn hp
    exact hn.2.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp)
      ((accuracy_anti hn.1).trans hs))
  · intro exponent
    filter_upwards [separated 0 zero_lt_one exponent] with n hn
    exact hn _ _ (by simp [Polytope.Objective.gap_extremes])

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Superpolynomial graph diameter of simple polytopes

Theorem 1.1 gives one family for each prescribed subpolynomial face-move allowance.
Specializing to edges gives `graph_diameter_beats_polynomials`, where the same family
works for every real polynomial. Theorem 1.2 instead prescribes dimension and facet excess.

The construction and its numerical layer bound follow *Superpolynomial graph diameter of
simple polytopes*.
-/

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

/-- Theorem 1.1 with explicit vertices attaining the extreme objective values. -/
theorem main_oai :
  ∀ moves : ℕ → ℕ, (∀ n, 0 < moves n) → Subpolynomial moves →
    ∃ family : ℕ → Example,
      (∀ᶠ n in atTop, let poly := (family n).poly
        Simple poly.body ∧ (graph poly.body 1).Connected ∧ poly.facetCount = n) ∧
      Subpolynomial (fun n => (family n).poly.dimension) ∧
      Superpolynomial (fun n => (family n).poly.dist (moves n)
        (family n).obj.high (family n).obj.low) ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ first last : (family n).poly.V, (n : ℝ) ^ (-alpha) ≤ (family n).obj.gap first last →
          (n : ℝ) ^ exponent ≤ (family n).poly.dist (moves n) first last := main_of_cap capped

end OAI.Geometry.Hirsch
end
end

theorem solution : type_of% @OAI.Geometry.Hirsch.main_oai := @OAI.Geometry.Hirsch.main_oai
