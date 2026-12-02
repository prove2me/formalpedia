-- Prove2me | solution 1 for OAI.Geometry.Hirsch.capped
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T20:47:52.689749+00:00
-- url     : https://prove2.me/submissions/9c6ba714-d713-4f74-90d6-d0306d1d563d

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
import Theorems.hex_f8.hex_98.Thm_OAI_Geometry_Hirsch_finiteScale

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

end Polytope
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Perturbation
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module Filter
open scoped Topology

namespace OAI.Geometry.Hirsch

variable {Space Row Coord : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] [Fintype Row]

namespace Data

theorem dense_rational_vector (Index : Type) :
    Dense {vec : Index → ℝ | ∀ idx, ∃ rat : ℚ, vec idx = rat} := by
  have hd := DenseRange.piMap (fun _ : Index => (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)))
  apply hd.mono
  rintro _ ⟨vec, rfl⟩ idx
  exact ⟨vec idx, rfl⟩

omit [FiniteDimensional ℝ Space] in
theorem dense_regular_rhs (normals : Row → Space →L[ℝ] ℝ) :
    Dense {rhs | (sys (normals, rhs)).Regular ∧ ∀ row, ∃ rat : ℚ, rhs row = rat} := by
  let bad := {rows | consistent normals rows ≠ ⊤}
  let avoid := fun rows : bad => (consistent normals rows.val : Set (Row → ℝ))ᶜ
  have ho : ∀ rows, IsOpen (avoid rows) :=
    fun rows => (consistent normals rows.val).closed_of_finiteDimensional.isOpen_compl
  have hd : ∀ rows, Dense (avoid rows) := by
    intro rows
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra hn
    exact rows.property ((consistent normals rows.val).eq_top_of_nonempty_interior'
      (nonempty_iff_ne_empty.mpr hn))
  apply ((dense_iInter_of_isOpen ho hd).inter_of_isOpen_left (dense_rational_vector Row)
    (isOpen_iInter_of_finite ho)).mono
  rintro rhs ⟨hr, hrat⟩
  refine ⟨?_, hrat⟩
  intro point _ values
  let rows := (sys (normals, rhs)).active point
  have he : consistent normals rows = ⊤ := by
    by_contra hn
    exact mem_iInter.mp hr ⟨rows, hn⟩ ⟨point, fun row hh => hh⟩
  exact (show values ∈ consistent normals rows by rw [he]; trivial)

theorem dense_rational_normal [Fintype Coord] (basis : Basis Coord ℝ Space) :
    Dense {lin : Space →L[ℝ] ℝ | ∀ idx, ∃ rat : ℚ, lin (basis idx) = rat} := by
  let eqv := (basis.constr ℝ (M' := ℝ)).trans LinearMap.toContinuousLinearMap
  have hc := eqv.toLinearMap.continuous_of_finiteDimensional
  have hd := eqv.surjective.denseRange.dense_image hc (dense_rational_vector Coord)
  apply hd.mono
  rintro _ ⟨vec, hv, rfl⟩ idx
  change ∃ rat : ℚ, (basis.constr ℝ vec) (basis idx) = rat
  rw [Basis.constr_basis]
  exact hv idx

theorem exists_rational_regular [Fintype Coord] (basis : Basis Coord ℝ Space)
    {data : Data Space Row} {prop : Data Space Row → Prop} (he : ∀ᶠ other in 𝓝 data, prop other) :
    ∃ other, prop other ∧ other.sys.Regular ∧
      (∀ row coord, ∃ rat : ℚ, other.sys.normal row (basis coord) = rat) ∧
      (∀ row, ∃ rat : ℚ, other.sys.rhs row = rat) := by
  obtain ⟨left, hl, right, hr, hsub⟩ := mem_nhds_prod_iff.mp he
  have hd := dense_pi (Set.univ : Set Row) (fun _ _ => dense_rational_normal basis)
  obtain ⟨normals, hm, hn⟩ := mem_closure_iff_nhds.mp (hd data.1) left hl
  obtain ⟨rhs, hv, hreg, hrat⟩ :=
    mem_closure_iff_nhds.mp (dense_regular_rhs normals data.2) right hr
  exact ⟨(normals, rhs), hsub ⟨hm, hv⟩, hreg, fun row => hn row (mem_univ _), hrat⟩

omit [FiniteDimensional ℝ Space] [Fintype Row] in
theorem Strict.mem {data : Data Space Row} {point : Space} (hp : data.Strict point) :
    point ∈ data.sys.body := fun row => (hp row).le

omit [FiniteDimensional ℝ Space] in
theorem Strict.eventually {data : Data Space Row} {point : Space} (hp : data.Strict point) :
    ∀ᶠ other in 𝓝 data, other.Strict point := by
  apply eventually_all.mpr
  intro row
  exact (isOpen_lt (by fun_prop) (by fun_prop) :
    IsOpen {other : Data Space Row | other.2 row < other.1 row point}).mem_nhds (hp row)

omit [FiniteDimensional ℝ Space] [Fintype Row] in
theorem closed_body {Param : Type} [TopologicalSpace Param]
    {get : Param → Data Space Row} {point : Param → Space}
    (hg : Continuous get) (hp : Continuous point) :
    IsClosed {param | point param ∈ (get param).sys.body} := by
  change IsClosed {param | ∀ row, (get param).2 row ≤ (get param).1 row (point param)}
  rw [ofPred_forall]
  exact isClosed_iInter fun row => isClosed_le (by fun_prop) (by fun_prop)

theorem uniform_compact {data : Data Space Row} (hc : IsCompact data.sys.body)
    {point : Space} (hp : data.Strict point) :
    ∃ box : Set Space, IsCompact box ∧ ∀ᶠ other in 𝓝 data, other.sys.body ⊆ box := by
  obtain ⟨radius, hb⟩ := hc.isBounded.subset_ball point
  have hr : 0 < radius := by simpa using hb hp.mem
  have hev : ∀ᶠ other in 𝓝 data, ∀ pt ∈ Metric.sphere point radius, pt ∉ other.sys.body := by
    apply (isCompact_sphere point radius).eventually_forall_of_forall_eventually
    intro pt ht
    apply (closed_body continuous_fst continuous_snd).isOpen_compl.mem_nhds
    intro hh
    exact (Metric.mem_ball.mp (hb hh)).ne (Metric.mem_sphere.mp ht)
  refine ⟨Metric.closedBall point radius, isCompact_closedBall _ _, ?_⟩
  filter_upwards [hev, hp.eventually] with other ho hw pt ht
  by_contra hn
  have hh : radius ≤ dist pt point := (not_le.mp hn).le
  obtain ⟨mid, hm, he⟩ := other.sys.convex_body.isPreconnected.intermediate_value hw.mem ht
    (show ContinuousOn (fun mid => dist mid point) _ from (continuous_id.dist continuous_const).continuousOn)
    ⟨by simpa using hr.le, hh⟩
  exact ho mid he hm

end Data
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Stability
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module Filter
open scoped Topology

namespace OAI.Geometry.Hirsch

variable {Space Row Coord : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] [Fintype Row]

theorem System.Regular.cost_card {sys : System Space Row} (reg : sys.Regular)
    {moves : ℕ} {obj : Space →ₗ[ℝ] ℝ} {sep : ℝ} {cost : ℕ}
    (hc : sys.Cost (sys.lowDim moves) obj sep cost) :
    sys.Cost (manyRows Space moves) obj sep cost := by
  intro len pts ⟨hp, ha⟩
  refine hc len pts ⟨hp, fun idx => ?_⟩
  obtain ⟨rows, hn, hl, hr⟩ := ha idx
  have hh := reg.rank (hp _) hl
  exact ⟨rows, by unfold manyRows at hn; unfold System.lowDim; omega, hl, hr⟩

namespace Data

omit [FiniteDimensional ℝ Space] [Fintype Row] in
theorem closed_active {Param : Type} [TopologicalSpace Param]
    {get : Param → Data Space Row} {point : Param → Space}
    (hg : Continuous get) (hp : Continuous point) (rows : Set Row) :
    IsClosed {param | rows ⊆ (get param).sys.active (point param)} := by
  change IsClosed {param | ∀ row ∈ rows, (get param).1 row (point param) = (get param).2 row}
  simp only [ofPred_forall]
  exact isClosed_iInter fun row => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

omit [FiniteDimensional ℝ Space] in
theorem closed_chain (allowed : Set Row → Prop) (len : ℕ) :
    IsClosed {pair : Data Space Row × (Fin (len + 1) → Space) |
      pair.1.sys.Chain allowed pair.2} := by
  simp only [System.Chain, ofPred_and, ofPred_forall, ofPred_exists]
  refine (isClosed_iInter fun idx => closed_body continuous_fst (by fun_prop)).inter ?_
  refine isClosed_iInter fun idx => isClosed_iUnion_of_finite fun rows => ?_
  exact isClosed_const.inter ((closed_active continuous_fst (by fun_prop) rows).inter
    (closed_active continuous_fst (by fun_prop) rows))

variable {data : Data Space Row} {allowed : Set Row → Prop} {cost moves : ℕ}
  {obj : Space →ₗ[ℝ] ℝ} {sep : ℝ} {first last : Space}

theorem stable_cost (compact : IsCompact data.sys.body) (hp : data.Strict first)
    (hc : data.sys.Cost allowed obj sep cost) :
    ∀ᶠ other in 𝓝 data, IsCompact other.sys.body ∧ other.sys.Cost allowed obj sep cost := by
  obtain ⟨box, hb, hev⟩ := uniform_compact compact hp
  have hshort : ∀ᶠ other in 𝓝 data, ∀ len : Fin cost,
      ∀ pts ∈ univ.pi (fun _ : Fin (len.val + 1) => box),
        ¬(other.sys.Chain allowed pts ∧ sep ≤ |obj (pts 0) - obj (pts (Fin.last len.val))|) := by
    apply eventually_all.mpr
    intro len
    apply (isCompact_univ_pi fun _ => hb).eventually_forall_of_forall_eventually
    intro pts _
    have hcont := obj.continuous_of_finiteDimensional
    have hcl : IsClosed {pair : Data Space Row × (Fin (len.val + 1) → Space) |
        sep ≤ |obj (pair.2 0) - obj (pair.2 (Fin.last len.val))|} :=
      isClosed_le continuous_const (by fun_prop)
    apply ((closed_chain allowed len.val).inter hcl).isOpen_compl.mem_nhds
    exact fun hh => len.isLt.not_ge (hc len pts hh.1 hh.2)
  filter_upwards [hev, hshort] with other ho hs
  refine ⟨hb.of_isClosed_subset other.sys.isClosed_body ho, ?_⟩
  intro len pts hh hsep
  by_contra! hn
  exact hs ⟨len, hn⟩ pts (fun idx _ => ho (hh.1 idx)) ⟨hh, hsep⟩

theorem regularize (compact : IsCompact data.sys.body) (hf : data.Strict first)
    (hl : data.Strict last) (hc : data.sys.Cost (data.sys.lowDim moves) obj sep cost) :
    ∃ other : Data Space Row, IsCompact other.sys.body ∧ other.Strict first ∧ other.Strict last ∧
      other.sys.Cost (manyRows Space moves) obj sep cost := by
  have he := (stable_cost compact hf hc).and (hf.eventually.and hl.eventually)
  have ht : Tendsto (fun rhs => (data.1, rhs)) (𝓝 data.2) (𝓝 data) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨rhs, ⟨⟨hb, hh⟩, hfirst, hlast⟩, hreg, _⟩ :=
    mem_closure_iff_nhds.mp (dense_regular_rhs data.1 data.2) _ (ht.eventually he)
  exact ⟨(data.1, rhs), hb, hfirst, hlast, hreg.cost_card hh⟩

end Data

theorem Polytope.distance_of_cost (poly : Polytope) (reg : poly.sys.Regular)
    {obj : poly.Space →ₗ[ℝ] ℝ} {sep : ℝ} {cost moves : ℕ} (hm : 1 ≤ moves)
    (hc : poly.sys.Cost (manyRows poly.Space moves) obj sep cost)
    (first last : poly.V) (hs : sep ≤ |obj first.val - obj last.val|) :
    cost ≤ poly.dist moves first last := by
  obtain ⟨walk, he⟩ := (poly.connected reg hm first last).exists_walk_length_eq_dist
  change cost ≤ (graph poly.body moves).dist first last
  rw [← he]
  let pts := fun idx : Fin (walk.length + 1) => (walk.getVert idx.val).val
  refine hc walk.length pts ⟨fun idx => (walk.getVert idx.val).property.1, fun idx => ?_⟩ ?_
  · have ha := ((poly.adj_iff reg).mp (walk.adj_getVert_succ idx.isLt)).2
    exact ⟨_, ha, inter_subset_left, inter_subset_right⟩
  · simpa [pts] using hs

theorem rationalize [Fintype Coord] (basis : Basis Coord ℝ Space)
    {data : Data Space Row} {obj : Space →ₗ[ℝ] ℝ} {sep : ℝ} {cost moves : ℕ}
    {first last : Space} (compact : IsCompact data.sys.body)
    (hf : data.Strict first) (hl : data.Strict last) (hgap : 1 ≤ obj last - obj first)
    (hm : 1 ≤ moves) (hc : data.sys.Cost (data.sys.lowDim moves) obj sep cost) :
    ∃ poly : Polytope, ∃ objective : poly.Objective, poly.sys.Regular ∧
      poly.dimension = finrank ℝ Space ∧ poly.facetCount ≤ Fintype.card Row ∧
      ∀ src dst, sep ≤ objective.gap src dst → cost ≤ poly.dist moves src dst := by
  obtain ⟨realData, hb, hfirst, hlast, hcost⟩ := Data.regularize compact hf hl hc
  obtain ⟨rat, ⟨⟨hcompact, hc'⟩, hf', hl'⟩, reg, hn, hr⟩ := Data.exists_rational_regular basis
    ((Data.stable_cost hb hfirst hcost).and (hfirst.eventually.and hlast.eventually))
  let poly : Polytope := {
    Space := Space, Coord := Coord, Row := Row, basis := basis, sys := rat.sys,
    rationalNormal := hn, rationalRhs := hr, compact := hcompact, nonempty := ⟨first, hf'.mem⟩ }
  obtain ⟨high, hu⟩ := vertex_max hcompact poly.nonempty obj
  obtain ⟨low, hd⟩ := vertex_max hcompact poly.nonempty (-obj)
  simp only [LinearMap.neg_apply, neg_le_neg_iff] at hd
  have hw : 1 ≤ obj high.val - obj low.val := by linarith [hu _ hl'.mem, hd _ hf'.mem]
  let objective : poly.Objective :=
    ⟨obj, low, high, fun pt hp => ⟨hd pt hp, hu pt hp⟩, by change obj low.val < obj high.val; linarith⟩
  refine ⟨poly, objective, reg, reg.dim_body poly.nonempty, ?_, ?_⟩
  · change (facets rat.sys.body).ncard ≤ _
    rw [reg.facet_count]
    simpa using ncard_le_ncard (subset_univ rat.sys.used)
  · intro src dst hsep
    apply poly.distance_of_cost reg hm hc' src dst
    exact hsep.trans (div_le_self (abs_nonneg _) hw)

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Blocking
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Layer.instNonemptyPlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Tuned.line_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

namespace Blocking

variable {Coord Row : Type} (block : Blocking Coord Row)

variable [Fintype Coord] [Fintype Row]

omit [Fintype Row] in
theorem mem_capped {margin roof : ℝ} {pt : Timed Coord} :
    pt ∈ (block.capped margin roof).body ↔ pt ∈ block.system.body ∧
      pt.1 ∈ Icc (-margin) (1 + margin) ∧ total pt.2 ≤ roof := by
  constructor
  · intro hp
    exact ⟨fun row => hp (.inl row), ⟨hp (.inr (some false)), neg_le_neg_iff.mp (hp (.inr (some true)))⟩,
      neg_le_neg_iff.mp (hp (.inr none))⟩
  · rintro ⟨hp, ⟨hl, hu⟩, ht⟩ (row | (_ | (_ | _)))
    exacts [hp row, neg_le_neg ht, hl, neg_le_neg hu]

theorem strict_witnesses {margin : ℝ} (hm : 0 < margin) :
    ∃ roof vec, ∀ time ∈ Icc (0 : ℝ) 1,
      (Data.ofSystem (block.capped margin roof)).Strict (time, vec) := by
  obtain ⟨level, hl⟩ := Finite.bddAbove_range
    (fun row => (|block.slope row| + block.offset row) / block.coeff row 1)
  let vec : Vec Coord := (level + 1) • 1
  refine ⟨total vec + 1, vec, ?_⟩
  rintro time ⟨ht, hu⟩ (row | (_ | (_ | _)))
  · change block.offset row < block.coeff row vec - block.slope row * time
    have hc := (div_le_iff₀ (block.positive row)).mp (hl (mem_range_self row))
    have hs := (mul_le_mul_of_nonneg_right (le_abs_self (block.slope row)) ht).trans
      (mul_le_of_le_one_right (abs_nonneg _) hu)
    rw [show vec = _ from rfl, map_smul, smul_eq_mul]
    linarith [block.positive row]
  · change -(total vec + 1) < -total vec
    linarith
  · change -margin < time
    linarith
  · change -(1 + margin) < -time
    linarith

omit [Fintype Row] in
theorem compact_capped (margin roof : ℝ) : IsCompact (block.capped margin roof).body := by
  classical
  choose row weight hw he using block.individual
  let lower := fun idx => (block.offset (row idx) - |block.slope (row idx)| * (1 + margin)) / weight idx
  let upper := fun idx => roof - ∑ other ∈ Finset.univ.erase idx, lower other
  apply (isCompact_Icc (a := (-margin, lower)) (b := (1 + margin, upper))).of_isClosed_subset
    (block.capped margin roof).isClosed_body
  intro pt hp
  obtain ⟨hf, ht, hu⟩ := block.mem_capped.mp hp
  have hl : lower ≤ pt.2 := by
    intro idx
    apply (div_le_iff₀ (hw idx)).mpr
    have hh := (block.mem_slice pt).mpr hf (row idx)
    change block.slope (row idx) * pt.1 + block.offset (row idx) ≤ block.coeff (row idx) pt.2 at hh
    rw [he idx, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at hh
    have hab : |pt.1| ≤ 1 + margin := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hv := mul_le_mul_of_nonneg_left hab (abs_nonneg (block.slope (row idx)))
    rw [← abs_mul] at hv
    linarith [neg_abs_le (block.slope (row idx) * pt.1)]
  refine ⟨⟨ht.1, hl⟩, ht.2, fun idx => ?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ.erase idx) (fun other _ => hl other)
  rw [total_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)] at hu
  change pt.2 idx ≤ roof - _
  linarith

omit [Fintype Row] in
theorem thin_of_capped {margin roof : ℝ} {moves : ℕ} {rows : Set (Row ⊕ Option Bool)}
    {pt : Timed Coord} (hp : pt ∈ (block.capped margin roof).locus rows)
    (hd : (block.capped margin roof).lowDim moves rows) :
    pt ∈ block.thin (moves + 1) := by
  let dirs := (block.slice pt.1).directions (block.system.active pt)
  let sumDir := total.domRestrict dirs
  let embed := (LinearMap.inr ℝ ℝ (Vec Coord)).comp dirs.subtype
  have hmap : ∀ dir ∈ sumDir.ker, embed dir ∈ (block.capped margin roof).directions rows := by
    intro dir hz
    apply (System.mem_directions _).mpr
    rintro (row | (_ | (_ | _))) hr
    · have ha : row ∈ block.system.active pt := hp.2 hr
      have hh := ((block.slice pt.1).mem_directions.mp dir.property) row ha
      change block.coeff row dir.val - block.slope row * 0 = 0
      simpa [slice] using hh
    · change -total dir.val = 0
      exact neg_eq_zero.mpr hz
    · rfl
    · exact neg_zero
  have hi : Function.Injective (embed.restrict hmap) := by
    intro first last he
    exact Subtype.ext (Subtype.ext (congrArg (fun v => v.val.2) he))
  have hk := (LinearMap.finrank_le_finrank_of_injective hi).trans hd
  have hr : finrank ℝ sumDir.range ≤ 1 := by simpa using sumDir.range.finrank_le
  have he := sumDir.finrank_range_add_finrank_ker
  refine ⟨(block.mem_capped.mp hp.1).1, ?_⟩
  change finrank ℝ dirs ≤ moves + 1
  omega

end Blocking
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Crossing
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Tuned.line_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module Filter

namespace OAI.Geometry.Hirsch

theorem grid_spanned {scale : ℕ} (hs : 0 < scale) {first last : ℝ}
    (hf : first ∈ Icc (-(1 / (scale : ℝ))) (1 + 1 / scale))
    (hl : last ∈ Icc (-(1 / (scale : ℝ))) (1 + 1 / scale))
    (hgap : 8 / (scale : ℝ) ≤ |first - last|) :
    ∃ idx, Spans first last ((grid scale hs).left idx) ((grid scale hs).right idx) := by
  have hp : (0 : ℝ) < scale := by positivity
  let lo := min first last * scale
  let hi := max first last * scale
  have hlow : -1 ≤ lo := by
    apply (div_le_iff₀ hp).mp
    simpa only [neg_div] using le_min hf.1 hl.1
  have hhigh : hi ≤ scale + 1 := by
    apply (le_div_iff₀ hp).mp
    simpa [add_div, hp.ne'] using max_le hf.2 hl.2
  have hdiff : 8 ≤ hi - lo := by
    rw [show hi - lo = |first - last| * scale by
      unfold hi lo; rw [← sub_mul, max_sub_min_eq_abs, abs_sub_comm]]
    exact (div_le_iff₀ hp).mp hgap
  let idx := ⌊lo + 1⌋₊
  have hle : (idx : ℝ) ≤ lo + 1 := Nat.floor_le (by linarith)
  have hlt : lo + 1 < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv : idx < scale := Nat.cast_lt.mp (show (idx : ℝ) < scale by linarith)
  refine ⟨⟨idx, hv⟩, (le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · change lo ≤ idx + 1/4
    linarith
  · change (idx : ℝ) + 3/4 ≤ hi
    linarith

theorem Polytope.Objective.gap_le_one {poly : Polytope} (obj : poly.Objective)
    (first last : poly.V) : obj.gap first last ≤ 1 := by
  apply (div_le_one (sub_pos.mpr obj.positive)).mpr
  have hf := obj.bounds _ first.property.1
  have hl := obj.bounds _ last.property.1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cappedSeed_of_grid {degree scale mult : ℕ} {eta gamma : ℝ}
    (hd : 2 ≤ degree) (hs : 8 ≤ scale) (hg : 0 < gamma)
    (seed : CrossingSeed (degree + 1) scale mult eta gamma (grid scale (by omega))) :
    CappedSeed degree scale mult eta gamma := by
  classical
  obtain ⟨Coord, Row, ic, ir, block, hdim, hfac, _, hcross⟩ := seed
  let := ic
  let := ir
  have hp : (0 : ℝ) < scale := by exact_mod_cast (show 0 < scale by omega)
  have hge : (8 : ℝ) ≤ scale := by exact_mod_cast hs
  let margin := 1 / (scale : ℝ)
  let moves := ⌊(scale : ℝ) ^ gamma⌋₊
  have hm : 1 ≤ moves := Nat.le_floor (by simpa using Real.one_le_rpow (by linarith : (1 : ℝ) ≤ scale) hg.le)
  obtain ⟨roof, vec, hv⟩ := block.strict_witnesses (margin := margin) (by positivity)
  let sys := block.capped margin roof
  let obj := LinearMap.fst ℝ ℝ (Vec Coord)
  have hc : sys.Cost (sys.lowDim moves) obj (8 / scale) (mult * scale ^ degree) := by
    intro len pts ⟨hpts, ha⟩ hgap
    have hseg : Segments (block.thin (moves + 1)) pts := by
      intro idx pt hpt
      obtain ⟨rows, hr, hl, hu⟩ := ha idx
      have hf := (sys.isFace_locus rows).convex.segment_subset ⟨hpts _, hl⟩ ⟨hpts _, hu⟩ hpt
      exact block.thin_of_capped hf hr
    obtain ⟨idx, hi⟩ := grid_spanned (show 0 < scale by omega)
      (block.mem_capped.mp (hpts 0)).2.1 (block.mem_capped.mp (hpts (Fin.last len))).2.1 hgap
    have hb := hcross idx len pts hseg hi
    simp only [Nat.add_sub_cancel] at hb
    omega
  let basis := (Basis.singleton Unit ℝ).prod (Pi.basisFun ℝ Coord)
  obtain ⟨poly, objective, reg, hpd, hpf, hcost⟩ := rationalize basis (data := Data.ofSystem sys)
    (obj := obj) (block.compact_capped margin roof) (hv 0 (by simp)) (hv 1 (by simp))
    (by change 1 ≤ (1 : ℝ) - 0; norm_num) hm hc
  refine ⟨poly, objective, reg, ?_, ?_, ?_⟩
  · rw [hpd]
    simpa [Nat.add_comm] using hdim
  · apply le_trans (Nat.cast_le.mpr hpf)
    simpa using hfac
  intro first last
  let gap := objective.gap first last
  have hu : gap ≤ 1 := objective.gap_le_one first last
  constructor
  · intro he
    apply hcost
    rw [he]
    exact (div_le_one hp).mpr hge
  by_cases hsep : 8 / (scale : ℝ) ≤ gap
  · have hb := hcost first last hsep
    have he : max 0 ((scale : ℝ) * gap - 8) ≤ scale :=
      max_le hp.le (by nlinarith)
    calc
      _ ≤ mult * (scale : ℝ) ^ (degree - 1) * scale := mul_le_mul_of_nonneg_left he (by positivity)
      _ = (mult * scale ^ degree : ℕ) := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ degree), Nat.cast_mul, Nat.cast_pow]
      _ ≤ _ := Nat.cast_le.mpr hb
  · have hh := (lt_div_iff₀ hp).mp (lt_of_not_ge hsep)
    rw [max_eq_left (show (scale : ℝ) * objective.gap first last - 8 ≤ 0 by unfold gap at hh; linarith)]
    simp

theorem cap_of_crossing (seed : FiniteScale) : CapLemma := by
  intro degree hd eta he he'
  obtain ⟨base, hb, gamma, hg, hs⟩ := seed (degree + 1) (by omega) eta he he'
  refine ⟨base, hb, gamma, hg, ?_⟩
  filter_upwards [hs, eventually_ge_atTop 3] with height hh hheight mult hm
  have hscale : 8 ≤ base ^ height := calc
    8 = 2 ^ 3 := rfl
    _ ≤ base ^ height := by gcongr; omega
  exact cappedSeed_of_grid hd hscale hg (hh mult hm _)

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

/-- The crossing construction after capping, perturbation and rationalization. -/
theorem capped_oai : CapLemma := cap_of_crossing finiteScale

end OAI.Geometry.Hirsch
end
end

theorem solution : type_of% @OAI.Geometry.Hirsch.capped_oai := @OAI.Geometry.Hirsch.capped_oai
