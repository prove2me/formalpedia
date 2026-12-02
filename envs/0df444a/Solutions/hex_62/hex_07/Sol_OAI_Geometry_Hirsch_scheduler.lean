-- Prove2me | solution 1 for OAI.Geometry.Hirsch.scheduler
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T20:47:57.714638+00:00
-- url     : https://prove2.me/submissions/efb63c4e-5f17-4993-8a80-02a69e59c5c0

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

section
-- module Solutions.OAIQ553HI.Hirsch_Programs
attribute [-instance] _root_.OAI.Geometry.Hirsch.Coloring.instFintypeElemRowGroup _root_.OAI.Geometry.Hirsch.Coloring.instFintypePick _root_.OAI.Geometry.Hirsch.Coloring.instNonemptyElemRowGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

namespace Program

theorem subset_closure (prog : Program) (support : Set prog.Coord) : support ⊆ prog.closure support :=
  fun idx hi => mem_iUnion₂.mpr ⟨idx, hi, prog.self_mem idx⟩

end Program

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Extension
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Layer.instNonemptyPlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Tuned.line_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter

namespace OAI.Geometry.Hirsch.Blocking

variable {Coord Row : Type} [Fintype Coord] [Finite Row] (block : Blocking Coord Row)

theorem extend_vertex {usable : Set Coord} {rhs : Row → ℝ}
    {pt : supported usable} (hv : pt ∈ (block.restriction usable rhs).body.extremePoints ℝ) :
    ∃ x : Vec Coord, (∀ r, rhs r ≤ block.coeff r x) ∧
      {r | block.coeff r x = rhs r} = Subtype.val '' (block.restriction usable rhs).active pt ∧
      ∀ d ∈ supported usable, (∀ r, block.coeff r x = rhs r → block.coeff r d = 0) → d = 0 := by
  classical
  let fill : Vec Coord := fun i => if i ∈ usable then 0 else 1
  let point := fun t : ℝ => pt.val + t • fill
  have same : ∀ t r, r ∈ block.retained usable → block.coeff r (point t) = block.coeff r pt.val := by
    intro t r hr
    exact block.local_eq r (fun i hi => by simp [point,fill,hr hi])
  have strict : ∀ᶠ t : ℝ in atTop, ∀ r, r ∉ block.retained usable → rhs r < block.coeff r (point t) := by
    apply eventually_all.mpr
    intro r
    by_cases hr : r ∈ block.retained usable
    · exact Eventually.of_forall fun _ hn => (hn hr).elim
    obtain ⟨i,hi,hn⟩ := not_subset.mp hr
    have hpos : 0 < block.coeff r fill := by
      apply (block.weight_pos hi).trans_le
      apply block.monotone
      intro j
      by_cases he : j = i
      · simp [fill,he,hn]
      · simp [fill,he]; split <;> norm_num
    filter_upwards [eventually_gt_atTop ((rhs r - block.coeff r pt.val) / block.coeff r fill)] with t ht _
    rw [show point t = _ + _ from rfl,map_add,map_smul,smul_eq_mul]
    linarith [(div_lt_iff₀ hpos).mp ht]
  obtain ⟨t,ht⟩ := strict.exists
  have he : {r | block.coeff r (point t) = rhs r} =
      Subtype.val '' (block.restriction usable rhs).active pt := by
    ext r
    constructor
    · intro hh
      have hr : r ∈ block.retained usable := by_contra fun hn => (ht r hn).ne' hh
      exact ⟨⟨r,hr⟩,(same _ _ hr).symm.trans hh,rfl⟩
    · rintro ⟨r,hh,rfl⟩
      exact (same _ _ r.property).trans hh
  refine ⟨point t,fun r => ?_,he,fun d hd hh => ?_⟩
  · by_cases hr : r ∈ block.retained usable
    · rw [same _ _ hr]
      exact hv.1 ⟨r,hr⟩
    · exact (ht r hr).le
  · have hmem : (⟨d,hd⟩ : supported usable) ∈
        (block.restriction usable rhs).directions ((block.restriction usable rhs).active pt) :=
      (System.mem_directions _).mpr fun r hr => hh r ((same t _ r.property).trans hr)
    rw [(System.vertex_iff hv.1).mp hv] at hmem
    exact congrArg Subtype.val (show (⟨d,hd⟩ : supported usable) = 0 from hmem)

end OAI.Geometry.Hirsch.Blocking
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Generic
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter Module
open scoped Topology

namespace OAI.Geometry.Hirsch

variable {Space Param Row : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  [FiniteDimensional ℝ Param] [Fintype Row]

theorem generic_affine (lin : Param →ₗ[ℝ] Space) (base : Space) (sub : Submodule ℝ Space) :
    IsOpen {param | base + lin param ∈ sub → ∀ dir, lin dir ∈ sub} ∧
    Dense {param | base + lin param ∈ sub → ∀ dir, lin dir ∈ sub} := by
  by_cases hh : ∀ dir, lin dir ∈ sub
  · simp [hh]
  have he : {param | base + lin param ∈ sub → ∀ dir, lin dir ∈ sub} =
      ((fun param => base + lin param) ⁻¹' (sub : Set Space))ᶜ := by ext; simp [hh]
  rw [he]
  refine ⟨(sub.closed_of_finiteDimensional.preimage
    (continuous_const.add lin.continuous_of_finiteDimensional)).isOpen_compl, ?_⟩
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hn
  obtain ⟨pt, hp⟩ := nonempty_iff_ne_empty.mpr hn
  have hm := interior_subset hp
  change base + lin pt ∈ sub at hm
  have hev : ∀ᶠ dir in 𝓝 (0 : Param), base + lin (pt + dir) ∈ sub := by
    have ht : Tendsto (fun dir => pt + dir) (𝓝 (0 : Param)) (𝓝 pt) := by
      simpa using (continuous_const_add pt).tendsto (0 : Param)
    exact ht.eventually (mem_interior_iff_mem_nhds.mp hp)
  have hint : (interior (sub.comap lin : Set Param)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hev] with dir hd
    rw [map_add, ← add_assoc] at hd
    simpa using sub.sub_mem hd hm
  have htop := (sub.comap lin).eq_top_of_nonempty_interior' hint
  exact hh (fun dir => show dir ∈ sub.comap lin by rw [htop]; trivial)

theorem generic_all {Index : Type} [Finite Index] {prop : Index → Param → Prop}
    (hh : ∀ idx, IsOpen {pt | prop idx pt} ∧ Dense {pt | prop idx pt}) :
    IsOpen {pt | ∀ idx, prop idx pt} ∧ Dense {pt | ∀ idx, prop idx pt} := by
  rw [ofPred_forall]
  exact ⟨isOpen_iInter_of_finite (fun idx => (hh idx).1),
    dense_iInter_of_isOpen (fun idx => (hh idx).1) (fun idx => (hh idx).2)⟩

namespace System

variable (sys : System Space Row)

theorem generic_assign (lin : Param →ₗ[ℝ] (Row → ℝ)) (base : Row → ℝ) :
    IsOpen {pt | sys.Generic lin (base + lin pt)} ∧ Dense {pt | sys.Generic lin (base + lin pt)} := by
  apply generic_all
  intro rows
  exact generic_affine lin base (Data.consistent (Data.ofSystem sys).1 rows)

omit [FiniteDimensional ℝ Space] [FiniteDimensional ℝ Param] [Fintype Row] in
theorem Generic.regular {sys : System Space Row} {lin : Param →ₗ[ℝ] (Row → ℝ)} {rhs}
    (hg : sys.Generic lin rhs) (hs : Function.Surjective lin) : (sys.assign rhs).Regular := by
  intro point _ values
  obtain ⟨dir, rfl⟩ := hs values
  exact hg _ ⟨point, Subset.rfl⟩ dir

omit [FiniteDimensional ℝ Param] in
theorem open_generic (lin : Param →ₗ[ℝ] (Row → ℝ)) : IsOpen {rhs | sys.Generic lin rhs} := by
  unfold Generic
  rw [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro rows
  let sub := Data.consistent (Data.ofSystem sys).1 rows
  change IsOpen {rhs | rhs ∈ sub → ∀ dir, lin dir ∈ sub}
  by_cases he : ∀ dir, lin dir ∈ sub
  · simp [he]
  · simp only [he, imp_false]
    exact sub.closed_of_finiteDimensional.isOpen_compl

omit [FiniteDimensional ℝ Space] [FiniteDimensional ℝ Param] [Fintype Row] in
theorem Generic.required {sys : System Space Row} {lin : Param →ₗ[ℝ] (Row → ℝ)} {rhs}
    (hg : sys.Generic lin rhs) {point : Space} {rows : Set Row}
    (hs : rows ⊆ (sys.assign rhs).active point) (hd : sys.directions rows = ⊥)
    {row : Row} (hr : row ∈ (sys.assign rhs).active point)
    (free : ∃ dir, lin dir row ≠ 0 ∧ ∀ other ≠ row, lin dir other = 0) : row ∈ rows := by
  by_contra hn
  obtain ⟨dir, hne, hf⟩ := free
  obtain ⟨delta, he⟩ := hg _ ⟨point, Subset.rfl⟩ dir
  have hz : delta ∈ sys.directions rows := sys.mem_directions.mpr fun other hh =>
    (he other (hs hh)).trans (hf other (fun eqn => hn (eqn ▸ hh)))
  rw [hd] at hz
  have hh := he row hr
  rw [show delta = 0 from hz, map_zero] at hh
  exact hne hh.symm

end System
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Nesting
attribute [-instance] _root_.OAI.Geometry.Hirsch.Coloring.instFintypeElemRowGroup _root_.OAI.Geometry.Hirsch.Coloring.instFintypePick _root_.OAI.Geometry.Hirsch.Coloring.instNonemptyElemRowGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {Coord Inner : Type} [Fintype Coord] [Fintype Inner]
  {region : Set (Timed Coord)} {inner : Set (Timed Inner)} {lo hi : ℝ} {cost : ℕ}

theorem Package.Fits.mono {pkg bank size rows span size' rows' span'}
    (hf : Package.Fits pkg bank size rows span) (hs : size ≤ size') (hr : rows ≤ rows')
    (ht : span ≤ span') : pkg.Fits bank size' rows' span' :=
  ⟨hf.1, hf.2.1.trans hs, hf.2.2.1.trans hr, fun row => (hf.2.2.2 row).trans ht⟩

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ProbeStability
attribute [-instance] _root_.OAI.Geometry.Hirsch.Coloring.instFintypeElemRowGroup _root_.OAI.Geometry.Hirsch.Coloring.instFintypePick _root_.OAI.Geometry.Hirsch.Coloring.instNonemptyElemRowGroup _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Tuned.line_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Coloring

variable {pkg : Package} {client : Program} {buckets : ℕ} (paint : Coloring pkg client buckets)

attribute [local instance] OAI.Geometry.Hirsch.Coloring.instFintypeRetained
theorem restrict_surjective (usable : Set pkg.prog.Coord) : Function.Surjective (paint.restrictMap usable false) := by
  classical
  intro values
  refine ⟨fun row => if hr : row ∈ pkg.block.retained usable then values ⟨row, hr⟩ else 0, ?_⟩
  ext row
  simp [restrictMap]

theorem open_generic (redOnly : Bool) : IsOpen {rhs | paint.Generic redOnly rhs} := by
  unfold Generic
  rw [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro usable
  exact ((pkg.block.restriction usable 0).open_generic _).preimage
    (continuous_pi fun idx => continuous_apply idx.val)

theorem generic_vary {Index : Type} [Finite Index] (base : Index → pkg.Row → ℝ) (redOnly : Bool) :
    Dense {delta | ∀ idx, paint.Generic redOnly (base idx + paint.vary redOnly delta)} := by
  apply And.right
  apply generic_all
  intro idx
  apply generic_all
  intro usable
  exact (pkg.block.restriction usable 0).generic_assign (paint.restrictMap usable redOnly) (base idx ∘ Subtype.val)

theorem open_pattern (bucket : Fin buckets) : IsOpen {rhs | paint.PatternTest bucket rhs} := by
  apply isOpen_iff_mem_nhds.mpr
  intro rhs hp
  apply eventually_all.mpr
  intro usable
  have hc : Continuous (fun rhs : pkg.Row → ℝ => rhs ∘ (Subtype.val : Retained pkg usable → pkg.Row)) :=
    continuous_pi fun idx => continuous_apply idx.val
  filter_upwards [hc.continuousAt.eventually ((pkg.block.restriction usable 0).stable_patterns _)]
    with other hh hv rows hd hn
  exact hp usable hv rows hd (hh rows hd hn)

theorem pattern_of_red {bucket : Fin buckets} {rhs : pkg.Row → ℝ} (hg : paint.Generic true rhs)
    (hv : paint.VertexTest bucket rhs) : paint.PatternTest bucket rhs := by
  classical
  rintro usable hu rows hd ⟨point, hp, hs⟩
  let sys := pkg.block.restriction usable rhs
  have hvertex : point ∈ sys.body.extremePoints ℝ := by
    apply (System.vertex_iff hp).mpr
    apply le_bot_iff.mp
    intro dir hh
    rw [← hd]
    exact (System.mem_directions _).mpr fun row hr => (System.mem_directions _).mp hh row (hs hr)
  have he : paint.represented bucket (Subtype.val '' rows) =
      paint.represented bucket (Subtype.val '' sys.active point) := by
    ext idx
    constructor
    · rintro ⟨row, hr, hh⟩
      exact ⟨row, image_mono hs hr, hh⟩
    · rintro ⟨_, ⟨row, hr, rfl⟩, hh⟩
      refine ⟨_, ⟨row, (hg usable).required hs hd hr ?_, rfl⟩, hh⟩
      have heq : paint.color row.val = some (bucket, idx) := hh
      refine ⟨Pi.single row.val 1, by simp [restrictMap, vary, heq], ?_⟩
      intro other hn
      have hn' : other.val ≠ row.val := fun he => hn (Subtype.ext he)
      by_cases hz : paint.color other.val = none <;> simp [restrictMap, vary, hn', hz]
  rw [he]
  exact hv usable hu point hvertex

theorem open_good (bucket : Fin buckets) : IsOpen {rhs | paint.Good bucket rhs} :=
  (paint.open_pattern bucket).inter (paint.open_generic false)

theorem probe_of_good {bucket : Fin buckets} {time tol : ℝ}
    (hh : ∀ rhs, (∀ row, |rhs row - (pkg.block.slice time).rhs row| < tol) → paint.Good bucket rhs) :
    paint.Probe bucket time tol := by
  intro usable rhs hr
  obtain ⟨ht, hg⟩ := hh rhs hr
  refine ⟨(hg usable).regular (paint.restrict_surjective usable), fun hu pt hp => ?_⟩
  exact ht usable hu _ ((System.vertex_iff hp.1).mp hp) ⟨pt, hp.1, Subset.rfl⟩

theorem perturb_probes {Index : Type} [Finite Index] (base : Index → pkg.Row → ℝ)
    (bucket : Index → Fin buckets) {eps : ℝ} (he : 0 < eps)
    (hv : ∀ delta : pkg.Row → ℝ, (∀ row, 0 ≤ delta row ∧ delta row < eps) →
      ∀ idx, paint.VertexTest (bucket idx) (base idx + paint.vary true delta)) :
    ∃ delta : pkg.Row → ℝ, (∀ row, |delta row| < eps) ∧
      ∀ idx, paint.Good (bucket idx) (base idx + delta) := by
  have ho : IsOpen {delta : pkg.Row → ℝ | ∀ row, delta row ∈ Ioo 0 eps} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun row => isOpen_Ioo.preimage (continuous_apply row)
  obtain ⟨raises, hg, hr⟩ := (paint.generic_vary base true).exists_mem_open ho
    ⟨fun _ => eps/2, fun _ => ⟨half_pos he, half_lt_self he⟩⟩
  let initial := paint.vary true raises
  have hsmall : ∀ row, |initial row| < eps := by
    intro row
    by_cases hn : paint.color row = none
    · simpa [initial, vary, hn] using he
    · simpa [initial, vary, hn, abs_of_pos (hr row).1] using (hr row).2
  have ht := hv raises (fun row => ⟨(hr row).1.le, (hr row).2⟩)
  have hpat : ∀ᶠ delta in 𝓝 initial, ∀ idx, paint.PatternTest (bucket idx) (base idx + delta) := by
    apply eventually_all.mpr
    intro idx
    exact ((paint.open_pattern _).preimage (continuous_const_add (base idx))).mem_nhds
      (paint.pattern_of_red (hg idx) (ht idx))
  have hnear : ∀ᶠ delta in 𝓝 initial, ∀ row, |delta row| < eps :=
    eventually_all.mpr fun row => (isOpen_lt (continuous_apply row).abs continuous_const).mem_nhds (hsmall row)
  obtain ⟨delta, ⟨hd, hp⟩, hh⟩ := mem_closure_iff_nhds.mp (paint.generic_vary base false initial) _ (hnear.and hpat)
  exact ⟨delta, hd, fun idx => ⟨hp idx, by simpa using hh idx⟩⟩

end OAI.Geometry.Hirsch.Coloring
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Reduction
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

theorem Bank.Schedules.mono {bank client : Bank} {count labels overhead span larger}
    (hh : bank.Schedules client count labels overhead span) (hle : span ≤ larger) :
    bank.Schedules client count labels overhead larger := by
  intro prog hp hm buckets hb ep
  obtain ⟨sch, hf⟩ := hh prog hp hm buckets hb ep
  exact ⟨sch, hf.mono le_rfl le_rfl hle⟩

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Samples
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer _root_.OAI.Geometry.Hirsch.Layer.instNonemptyPlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch

theorem Package.adjust_rhs (pkg : Package) (delta : pkg.Row → ℝ) (time : ℝ) :
    ((pkg.adjust delta).block.slice time).rhs = (pkg.block.slice time).rhs + delta := by
  funext row
  simp [Blocking.slice, add_assoc]

theorem Coloring.anchor_adjust {pkg client buckets} (paint : Coloring pkg client buckets)
    {time eps tol : ℝ} {bound : ℕ} (ha : paint.Anchor time (2 * eps) bound)
    (delta : pkg.Row → ℝ) (hd : ∀ row, |delta row| < eps) (ht : tol ≤ eps) :
    (paint.adjust delta).Anchor time tol bound := by
  intro vec hv
  have he : ∀ row, (pkg.adjust delta).block.slack row (time, vec) =
      pkg.block.slack row (time, vec) - delta row := by
    intro row
    simp only [Blocking.slack, Package.adjust, Pi.add_apply]
    ring
  have hl : ∀ row, -(2 * eps) < pkg.block.slack row (time, vec) := by
    intro row
    linarith [hv row, he row, (abs_lt.mp (hd row)).1]
  apply le_trans _ (ha vec hl)
  refine ncard_le_ncard ?_ (toFinite _)
  rintro bucket ⟨coord, row, hr, hh⟩
  refine ⟨coord, row, ?_, hh⟩
  change (pkg.adjust delta).block.slack row (time, vec) < tol at hr
  change pkg.block.slack row (time, vec) < 2 * eps
  linarith [he row, (abs_lt.mp (hd row)).2]

theorem Coloring.band {pkg client buckets} (paint : Coloring pkg client buckets)
    {time left right : ℝ} (ht : time ∈ Ioo left right) (bucket : Fin buckets)
    (hg : paint.Good bucket (pkg.block.slice time).rhs) :
    ∃ ph : Phases, left < ph.bandLeft ∧ ph.bandRight < right ∧ ∃ tol > 0,
      ∀ pt ∈ Icc ph.bandLeft ph.bandRight, paint.Probe bucket pt tol := by
  let rhs := fun pt => (pkg.block.slice pt).rhs
  have hc : Continuous rhs := continuous_pi fun row => by unfold rhs Blocking.slice; fun_prop
  obtain ⟨radius, hr, hh⟩ := Metric.mem_nhds_iff.mp ((paint.open_good bucket).mem_nhds hg)
  have he : ∀ᶠ pt in 𝓝 time, pt ∈ Ioo left right ∧ dist (rhs pt) (rhs time) < radius/2 :=
    Eventually.and (isOpen_Ioo.mem_nhds ht)
      (hc.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hr)))
  obtain ⟨width, hw, hnear⟩ := Metric.eventually_nhds_iff.mp he
  let ph : Phases := ⟨time - width/2, time - width/4, time + width/4, time + width/2,
    by linarith, by linarith, by linarith⟩
  have hband : ∀ pt ∈ Icc ph.bandLeft ph.bandRight,
      pt ∈ Ioo left right ∧ dist (rhs pt) (rhs time) < radius/2 := by
    rintro pt ⟨hl, hu⟩
    apply hnear
    rw [Real.dist_eq, abs_lt]
    dsimp [ph] at hl hu
    constructor <;> linarith
  have hle := ((ph.early.trans ph.ordered).trans ph.late).le
  refine ⟨ph, (hband _ (left_mem_Icc.mpr hle)).1.1, (hband _ (right_mem_Icc.mpr hle)).1.2,
    radius/2, half_pos hr, fun pt hp => paint.probe_of_good (fun other ho => ?_)⟩
  apply hh
  have hd : dist other (rhs pt) < radius/2 := (dist_pi_lt_iff (half_pos hr)).mpr
    (fun row => by rw [Real.dist_eq]; exact ho row)
  change dist other (rhs time) < radius
  linarith [dist_triangle other (rhs pt) (rhs time), (hband pt hp).2]

theorem Samples.schedule {client count buckets labels} {ep : Episodes count}
    (samples : Samples client ep buckets labels) {bank size rows span}
    (hf : samples.pkg.Fits bank size rows span) :
    ∃ sch : Schedule client ep buckets labels, sch.pkg.Fits bank size rows span := by
  let base := fun pair : Fin count × Fin buckets => (samples.pkg.block.slice (samples.time pair.1 pair.2)).rhs
  obtain ⟨delta, hd, hg⟩ := samples.paint.perturb_probes base Prod.snd samples.positive
    (fun delta hh pair => samples.probe delta hh pair.1 pair.2)
  let paint := samples.paint.adjust delta
  have hgood : ∀ idx bucket, paint.Good bucket
      ((samples.pkg.adjust delta).block.slice (samples.time idx bucket)).rhs := by
    intro idx bucket
    rw [Package.adjust_rhs]
    exact hg (idx, bucket)
  choose ph hl hu tol ht hp using fun idx bucket =>
    paint.band (samples.interior idx bucket) bucket (hgood idx bucket)
  let bounds : Option (Fin count × Fin buckets) → ℝ := fun opt =>
    opt.elim samples.eps (fun pair => tol pair.1 pair.2)
  have hpos : 0 < least bounds := by
    obtain ⟨_ | pair, he⟩ := least_attained bounds
    · exact he.symm ▸ samples.positive
    · exact he.symm ▸ ht pair.1 pair.2
  let sch : Schedule client ep buckets labels := {
    pkg := samples.pkg.adjust delta, paint := paint, phase := ph,
    contained := fun idx bucket => ⟨hl idx bucket, hu idx bucket⟩,
    tol := least bounds, positive := hpos,
    probe := fun idx bucket time hh usable rhs hr => hp idx bucket time hh usable rhs
      (fun row => (hr row).trans_le (least_le bounds (some (idx, bucket)))),
    anchor := fun idx time hh => samples.paint.anchor_adjust (samples.anchor idx time hh) delta hd
      (least_le bounds none),
    groupBound := samples.groupBound, spanBound := samples.spanBound }
  exact ⟨sch, hf⟩

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Forest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Forest

variable {Coord Choice : Type} {height : ℕ} (tree : Forest Coord Choice height)

theorem past_bound (path : List (Coord × Choice)) : (past path).ncard ≤ path.length := by
  induction path with
  | nil => simp
  | cons entry tail ih =>
    obtain ⟨idx, opt⟩ := entry
    rw [past_cons, List.length_cons]
    exact (ncard_insert_le ..).trans (Nat.add_le_add_right ih 1)

theorem ancestors_bound (idx : Coord) : (tree.ancestors idx).ncard ≤ height + 1 :=
  (ncard_insert_le ..).trans (Nat.add_le_add_right ((past_bound _).trans (tree.bounded idx)) 1)

variable {Index : Type} {coords : Index → Type} (seq : ∀ idx, Forest (coords idx) Choice height)

theorem accepts [Fintype Coord] [Nonempty Choice] :
    (bank Choice height).accepts tree.program := ⟨tree, rfl, rfl⟩

end Forest
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Word
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

namespace Word

variable {Choice : Type} {height : ℕ}

theorem size [Fintype Choice] : Fintype.card (Word Choice height) ≤ (Fintype.card Choice + 1)^height := by
  simpa using Fintype.card_le_of_injective (code (Choice := Choice) (height := height)) injective

theorem nonempty_of_viable {usable : Set (Word Choice height)}
    (hv : (tree Choice height).Viable usable) : usable.Nonempty := by
  obtain ⟨pick, hp⟩ := hv
  by_contra hn
  have hex : ∀ len ≤ height, ∃ word : Word Choice height,
      Live usable pick ((tree Choice height).path word) ∧ word.val.length = len := by
    intro len
    induction len with
    | zero => exact fun _ => ⟨⟨[], by simp⟩, live_nil usable pick, rfl⟩
    | succ len ih =>
      intro hh
      obtain ⟨word, hw, he⟩ := ih (by omega)
      refine ⟨⟨pick word :: word.val, by simpa [he]⟩, ?_, by simp [he]⟩
      exact (live_cons ..).mpr ⟨fun hi => hn ⟨word, hi⟩, rfl, hw⟩
  obtain ⟨word, hw, he⟩ := hex height le_rfl
  exact hn ⟨word, hp word hw (by simpa [tree] using he)⟩

end Word

theorem tracer (Choice : Type) [Fintype Choice] [Nonempty Choice] (height limit : ℕ) :
    (bank Choice height).Tracer limit ((limit + 1) * (Fintype.card Choice + 1)^height) (height + 1) := by
  let seq := fun _ : Fin (limit + 1) => Word.tree Choice height
  let tree := join seq
  refine ⟨tree.program, tree.accepts, ?_, ?_, tree.ancestors_bound⟩
  · intro usable hv
    have hh := (join_viable seq usable).mp hv
    choose coord hc using fun idx => Word.nonempty_of_viable (hh idx)
    let fn := fun idx => (⟨idx, coord idx⟩ : tree.program.Coord)
    have hi : Function.Injective fn := fun _ _ he => congrArg Sigma.fst he
    have hle := ncard_le_ncard_of_injOn fn (s := univ) (t := usable) (fun idx _ => hc idx) hi.injOn
    simpa using hle
  · change Fintype.card (Σ _ : Fin (limit + 1), Word Choice height) ≤ _
    simpa using Nat.mul_le_mul_left (limit + 1) (Word.size (Choice := Choice) (height := height))

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Projection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

variable {I A J B : Type} {n : ℕ}

theorem push_some {m : ℕ} (b : B) {rest : List B} (hh : rest.length < m) :
    push m (some b) rest = b :: rest := by simp [push, hh]

theorem trace_mem {m : ℕ} {f : A → Option B} {l : List A} {b : B}
    (hb : b ∈ trace m f l) : ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp [trace] at hb
  | cons a rest ih =>
    have hor : f a = some b ∨ b ∈ trace m f rest := by
      rw [trace, push] at hb
      split at hb
      · simpa using hb
      · exact Or.inr hb
    rcases hor with he | hr
    · exact ⟨a, by simp, he⟩
    · obtain ⟨x,hx,he⟩ := ih hr
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩

theorem trace_past (tree : Forest I A n) (m : ℕ) (f : I × A → Option B) :
    ∀ i j, j ∈ tree.ancestors i → trace m f (tree.path j) ⊆ trace m f (tree.path i) := by
  apply tree.induction_path
  · intro i he j hj
    have : j = i := by simpa [ancestors, he] using hj
    subst j
    exact fun _ hx => hx
  · intro i p a he ih j hj
    rw [ancestors, he, past_cons] at hj
    rcases hj with rfl | hj
    · exact fun _ hx => hx
    · intro x hx
      have hh := ih j hj hx
      rw [he, trace, push]
      split
      · exact List.mem_append_right _ hh
      · exact hh

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Compiler
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.impulse.endpt _root_.OAI.Geometry.Hirsch.Layer.impulse.price _root_.OAI.Geometry.Hirsch.Layer.impulse.width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

variable {I A : Type} {B V h H : ℕ} (tree : Forest I (Upgrade V A) (h + 2*H))

theorem compile_viable [Nonempty (Upgrade V A)] (usable : Set (Port I B V))
    (b : Fin B) (represented : Set I) (hv : (tree.compiled B).Viable usable)
    (hd : tree.physical.Descent usable b represented) : tree.Viable represented := by
  classical
  obtain ⟨pick,hp⟩ := hv
  obtain ⟨good,hg,hd⟩ := hd
  let c := fun i => tree.bankPath i (none : Option (Fin B))
  let t := fun i => tree.bankPath i (some b)
  let p := tree.physical.path
  let ok := fun i => Live usable pick (c i) ∧ Live usable pick (t i) ∧ good (p i) ∧
    (c i).length + (t i).length + (p i).length = (tree.path i).length
  have hc : ∀ i, (c i).length ≤ H := fun _ => trace_length ..
  have ht : ∀ i, (t i).length ≤ H := fun _ => trace_length ..
  have hl : ∀ i, (p i).length ≤ h := tree.physical.bounded
  have step : ∀ i, ∃ opt : Upgrade V A, ok i → i ∉ represented →
      (tree.path i).length < h + 2*H ∧ ∀ j, tree.path j = (i,opt) :: tree.path i → ok j := by
    intro i
    by_cases hi : ok i ∧ i ∉ represented
    swap
    · exact ⟨Classical.arbitrary _, fun hi' hn => (hi ⟨hi',hn⟩).elim⟩
    obtain ⟨⟨lc,lt,lg,le⟩,hn⟩ := hi
    have bc := hc i
    have bt := ht i
    have bl := hl i
    have next : ∀ j opt, tree.path j = (i,opt) :: tree.path i →
        c j = push H (changeBank none (i,opt)) (c i) ∧
        t j = push H (changeBank (some b) (i,opt)) (t i) ∧
        p j = push h (price (i,opt)) (p i) := by
      intro j opt hj
      simp [c,t,p,bankPath,physical,hj,trace]
    by_cases ready : Ready usable b i
    · obtain ⟨hh,label,hlabel⟩ := hd i lg ready hn
      change (p i).length < h at hh
      refine ⟨.inl label, fun _ _ => ⟨by omega, fun j hj => ?_⟩⟩
      obtain ⟨h₁,h₂,h₃⟩ := next j _ hj
      simp only [changeBank, price, push_none, push_some _ hh] at h₁ h₂ h₃
      unfold ok
      rw [h₁,h₂,h₃,hj]
      exact ⟨lc,lt,hlabel,by simp only [List.length_cons]; omega⟩
    · unfold Ready at ready
      obtain ⟨pos,hm⟩ := not_forall.mp ready
      rcases not_and_or.mp hm with hm | hm
      · let x : Port I B V := (i,none,pos)
        have hh : (c i).length < H := lt_of_le_of_ne bc (fun he => hm (hp x lc he))
        refine ⟨.inr (false,pos,pick x), fun _ _ => ⟨by omega, fun j hj => ?_⟩⟩
        obtain ⟨h₁,h₂,h₃⟩ := next j _ hj
        simp [changeBank, price, push_some _ hh] at h₁ h₂ h₃
        unfold ok
        rw [h₁,h₂,h₃,hj]
        exact ⟨(live_cons ..).mpr ⟨hm,rfl,lc⟩,lt,lg,by simp only [List.length_cons]; omega⟩
      · let x : Port I B V := (i,some b,pos)
        have hh : (t i).length < H := lt_of_le_of_ne bt (fun he => hm (hp x lt he))
        refine ⟨.inr (true,pos,pick x), fun _ _ => ⟨by omega, fun j hj => ?_⟩⟩
        obtain ⟨h₁,h₂,h₃⟩ := next j _ hj
        simp [changeBank, price, push_some _ hh] at h₁ h₂ h₃
        unfold ok
        rw [h₁,h₂,h₃,hj]
        exact ⟨lc,(live_cons ..).mpr ⟨hm,rfl,lt⟩,lg,by simp only [List.length_cons]; omega⟩
  choose upgrade hu using step
  have inv : ∀ i, Live represented upgrade (tree.path i) → ok i := by
    apply tree.induction_path
    · intro i he _
      simp [ok,c,t,p,physical,bankPath,he,trace,hg]
    · intro i j a he ih hi
      rw [he,live_cons] at hi
      exact (hu j (ih hi.2.2) hi.1).2 i (hi.2.1.symm ▸ he)
  exact ⟨upgrade, fun i hi he => by_contra fun hn => (hu i (inv i hi) hn).1.ne he⟩

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Footprint
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.impulse.endpt _root_.OAI.Geometry.Hirsch.Layer.impulse.price _root_.OAI.Geometry.Hirsch.Layer.impulse.width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

variable {I A J : Type} {B V h H : ℕ}

theorem fee_bound (b d : Fin B) (e : I × Upgrade V A) : (fee b d e).ncard ≤ 2 := by
  rcases e with ⟨i,label | ⟨_ | _,pos,a⟩⟩
  · exact (ncard_insert_le ..).trans (by simp)
  · simp [fee]
  · exact (ncard_insert_le ..).trans (by simp)

variable (tree : Forest I (Upgrade V A) (h+2*H))

theorem charge_bound (b d : Fin B) (i : I) : (tree.charge b d i).ncard ≤ 2 := by
  unfold charge
  cases (tree.path i).head? with
  | none => simp
  | some e => exact fee_bound b d e

theorem fee_subset (b d : Fin B) : ∀ i e, e ∈ tree.path i → fee b d e ⊆ tree.tolls b d i := by
  apply tree.induction_path
  · intro i he; simp [he]
  · intro i j opt he ih e hm
    rw [he,List.mem_cons] at hm
    rcases hm with rfl | hm
    · intro x hx
      exact mem_iUnion₂.mpr ⟨i,mem_insert ..,by simpa [charge,he] using hx⟩
    · intro x hx
      obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (ih _ hm hx)
      refine mem_iUnion₂.mpr ⟨p,?_,hx⟩
      rw [ancestors,he,past_cons]
      exact mem_insert_of_mem _ hp

theorem price_tolls (b d : Fin B) (i : I) {x : Port I B V}
    (hx : x ∈ tree.physical.prices B i) :
    x ∈ tree.tolls b d i ∧ x.1 ∈ tree.ancestors i ∧ x.2.1 ∈ roles b d := by
  obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨⟨j,opt⟩,hm,hh⟩ := trace_mem he
  cases opt with
  | inr _ => cases hh
  | inl label =>
    have heq : (j,label) = e := Option.some.inj hh
    subst e
    refine ⟨tree.fee_subset b d i _ hm hx,?_⟩
    have hj : j ∈ tree.ancestors i := Or.inr ⟨.inl label,hm⟩
    rcases hx with rfl | rfl <;> exact ⟨hj,mem_insert ..⟩

theorem bank_tolls (b d : Fin B) (i : I) {x : Port I B V}
    (hi : x.1 ∈ tree.ancestors i) (hr : x.2.1 ∈ roles b d) :
    past ((tree.compiled B).path x) ⊆ tree.tolls b d i := by
  rintro y ⟨a,ha⟩
  obtain ⟨⟨j,opt⟩,hm,hh⟩ := trace_mem (tree.trace_past H (changeBank x.2.1) i x.1 hi ha)
  obtain ⟨hj,hr',rfl⟩ := changeBank_parent hh
  apply tree.fee_subset b d i _ hm
  obtain ⟨p,role,pos⟩ := y
  dsimp at hj hr'
  subst p
  subst role
  simp only [roles,mem_insert_iff,mem_singleton_iff] at hr
  rcases hr with he | he | he <;> simp [he,fee]

variable [Fintype I] [Nonempty A]

theorem compile_support (b d : Fin B) (i : I) {s : Set (Port I B V)} {k : ℕ}
    (hf : tree.physical.Footprint b d i k s) :
    ∃ direct : Set (Port I B V), direct.ncard ≤ k ∧
      (tree.compiled B).program.closure s ⊆ direct ∪ tree.tolls b d i := by
  obtain ⟨direct,hk,hr,hs⟩ := hf
  refine ⟨direct,hk,fun y hy => ?_⟩
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
  have he : x ∈ direct ∪ tree.tolls b d i ∧ x.1 ∈ tree.ancestors i ∧ x.2.1 ∈ roles b d := by
    rcases hs hx with hm | hm
    · obtain ⟨hi,hb⟩ := hr x hm
      exact ⟨Or.inl hm,hi.symm ▸ mem_insert i _,hb⟩
    · obtain ⟨ht,hi,hb⟩ := tree.price_tolls b d i hm
      exact ⟨Or.inr ht,hi,hb⟩
  rcases hy with rfl | hy
  · exact he.1
  · exact Or.inr (tree.bank_tolls b d i he.2.1 he.2.2 hy)

theorem compile_span (b d : Fin B) (i : I) {s : Set (Port I B V)} {k : ℕ}
    (hf : tree.physical.Footprint b d i k s) :
    ((tree.compiled B).program.closure s).ncard ≤ k + 2 * (h+2*H+1) := by
  obtain ⟨direct,hk,hs⟩ := tree.compile_support b d i hf
  exact (ncard_le_ncard hs).trans ((ncard_union_le ..).trans (Nat.add_le_add hk
    ((union_bound _ _ 2 (fun j _ => tree.charge_bound b d j)).trans
      (Nat.mul_le_mul_left _ (tree.ancestors_bound i)))))

theorem compile_union [Nonempty (Upgrade V A)] (b : Fin B) (s : Set I)
    (f : I → Set (Port I B V)) (hf : ∀ i ∈ s, tree.physical.Footprint b b i 3 (f i)) :
    ((tree.compiled B).program.closure (⋃ i ∈ s, f i)).ncard ≤ 5 * (tree.program.closure s).ncard := by
  classical
  have hh : ∀ i, ∃ direct : Set (Port I B V), direct.ncard ≤ 3 ∧
      (i ∈ s → (tree.compiled B).program.closure (f i) ⊆ direct ∪ tree.tolls b b i) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨d,hk,hsub⟩ := tree.compile_support b b i (hf i hi)
      exact ⟨d,hk,fun _ => hsub⟩
    · exact ⟨∅,by simp,fun h => (hi h).elim⟩
  choose direct hk hsub using hh
  let covered := tree.program.closure s
  have ht : (tree.compiled B).program.closure (⋃ i ∈ s, f i) ⊆
      ⋃ i ∈ covered, direct i ∪ tree.charge b b i := by
    intro y hy
    obtain ⟨x,hx,ha⟩ := mem_iUnion₂.mp hy
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    rcases hsub i hi (mem_iUnion₂.mpr ⟨x,hx,ha⟩) with hd | hc
    · exact mem_iUnion₂.mpr ⟨i,tree.program.subset_closure s hi,Or.inl hd⟩
    · obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp hc
      exact mem_iUnion₂.mpr ⟨j,mem_iUnion₂.mpr ⟨i,hi,hj⟩,Or.inr hc⟩
  exact (ncard_le_ncard ht).trans (union_bound _ _ 5 (fun i _ =>
    (ncard_union_le ..).trans (Nat.add_le_add (hk i) (tree.charge_bound b b i))))

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Modules
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

variable {client : Program} {A : Type} [Nonempty A] {B V h H N : ℕ}
  (tree : Forest client.Coord (Upgrade V A) (h + 2*H))

theorem schedules [Nonempty (Upgrade V A)] {overhead : ℕ} (ho : 4*V ≤ overhead)
    (supply : ∀ (prog : Program) (tree : Forest prog.Coord (Upgrade V A) (h+2*H)),
      0 < Fintype.card prog.Coord → ∀ B, 0 < B → ∀ ep : Episodes N,
      Nonempty (tree.Modules ep B overhead)) :
    (bank A H).Schedules (bank (Upgrade V A) (h+2*H)) N V overhead (6*V + 2*(h+2*H+1)) := by
  rintro prog ⟨src,hv,ha⟩ hm B hb ep
  obtain ⟨mod⟩ := supply prog src hm B hb ep
  have he : prog.closure = src.program.closure := by
    funext s
    unfold Program.closure
    rw [ha]
  let samples : Samples prog ep B V := {
    pkg := src.device mod.block, paint := mod.paint, time := mod.time, interior := mod.interior,
    eps := mod.eps, positive := mod.positive, anchor := mod.anchor, groupBound := mod.groupBound,
    probe := by
      intro delta hd idx b usable hu sys pt hp
      rw [hv]
      exact src.compile_viable usable b _ hu (mod.probe delta hd idx b usable pt hp),
    spanBound := by
      intro b coords pick hp
      rw [he]
      exact src.compile_union b coords _ (fun i hi => mod.red b i _ (hp i hi)) }
  apply samples.schedule
  refine ⟨(src.compiled B).accepts,?_,mod.rows,?_⟩
  · change Fintype.card (Port prog.Coord B V) ≤ _
    simp only [Port,Position,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_bool]
    calc
      _ ≤ Fintype.card prog.Coord * ((2*B) * (2*V)) := by gcongr; omega
      _ = 4*V * (B * Fintype.card prog.Coord) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ho
  · intro row
    obtain ⟨b,d,i,hf⟩ := mod.support row
    exact src.compile_span b d i hf

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Signatures
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer _root_.OAI.Geometry.Hirsch.Layer.instNonemptyPlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Forest

namespace Signature

variable (V h : ℕ) [NeZero V]

theorem depth (k : ℕ) : (tower V h k).height + h = 2^k * h := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← ih]
    change h + 2 * (tower V h k).height + h = _
    omega

theorem degree (k : ℕ) : Fintype.card (tower V h k).Choice + 1 ≤ (2*V)^(3*k+1) := by
  have hv := NeZero.pos V
  induction k with
  | zero =>
    change Fintype.card Unit + 1 ≤ (2*V)^1
    rw [Fintype.card_unique, pow_one]
    omega
  | succ k ih =>
    change Fintype.card (Upgrade V (tower V h k).Choice) + 1 ≤ _
    rw [show 3*(k+1)+1 = 3+(3*k+1) by omega, pow_add]
    have hh : 4*V ≤ (2*V)^3 := by
      calc
        _ ≤ (2*V)^2 := by nlinarith
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    apply le_trans _ (Nat.mul_le_mul hh ih)
    simp only [Upgrade,Position,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    nlinarith

theorem bounds {k d : ℕ} (hk : k ≤ d) :
    2 * (tower V h k).height ≤ growth d * h ∧
    (3*k+1) * (tower V h k).height ≤ growth d * h := by
  have hh : (tower V h k).height ≤ 2^d*h := by
    calc
      _ ≤ 2^k*h := by rw [← depth V h k]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)
  unfold growth
  rw [mul_assoc]
  exact ⟨Nat.mul_le_mul (by omega) hh, Nat.mul_le_mul (by omega) hh⟩

theorem trace_bound {k d : ℕ} (hk : k ≤ d) (limit : ℕ) :
    let span := growth d * h + (6*V+2)
    (banks V h k).Tracer limit ((limit+1)*(2*V)^span) span := by
  obtain ⟨prog,ha,hl,hc,hs⟩ := tracer (tower V h k).Choice (tower V h k).height limit
  obtain ⟨h₁,h₂⟩ := bounds V h hk
  refine ⟨prog,ha,hl,hc.trans (Nat.mul_le_mul_left _ ?_),fun idx => (hs idx).trans (by omega)⟩
  calc
    _ ≤ ((2*V)^(3*k+1))^(tower V h k).height := Nat.pow_le_pow_left (degree V h k) _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by have := NeZero.pos V; omega) (by omega)

end Signature

theorem scheduler_of_modules (input : ModuleTheorem) : SchedulerTheorem := by
  intro d rate
  obtain ⟨L,V,overhead,hL,hV,hr,ho,hs⟩ := input (Signature.growth d * rate)
  let : NeZero V := ⟨hV.ne'⟩
  refine ⟨L,V,Signature.growth d,6*V+2,overhead,hL,hV,hr,fun h hh => ?_⟩
  refine ⟨Signature.banks V h,fun k hk limit => Signature.trace_bound V h hk limit,fun k hk => ?_⟩
  let sig := Signature.tower V h k
  have hb := (Signature.bounds V h (Nat.succ_le_of_lt hk)).1
  change 2*(h+2*sig.height) ≤ _ at hb
  exact (schedules ho (hs h sig.height hh sig.Choice)).mono (by omega)

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Dilation
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.dot_single _root_.OAI.Geometry.Hirsch.Layer.dot_zero _root_.OAI.Geometry.Hirsch.Layer.impulse.endpt _root_.OAI.Geometry.Hirsch.Layer.impulse.price _root_.OAI.Geometry.Hirsch.Layer.impulse.width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {V : ℕ}

variable {M : ℝ} {c z : Values V}

theorem dilation_two (hm : 0 ≤ M) {g : ℝ} (hg : 0 ≤ g) (hz : ∀ l, -g ≤ z l)
    (hh : M * (V * g) ≤ 1) : dilation M z ≤ 2 := by
  have hs : ∑ l, max (-z l) 0 ≤ V * g := by
    calc
      _ ≤ ∑ _ : Fin V, g := Finset.sum_le_sum fun l _ => max_le (neg_le.mp (hz l)) hg
      _ = _ := by simp
  unfold dilation
  linarith [mul_le_mul_of_nonneg_left hs hm]

theorem scaled_large (hm : 0 ≤ M) {l : Fin V} {a : ℝ} (ha : 0 ≤ a) (hh : a < scaled M z l) :
    a < z l := by
  have := le_mul_of_one_le_right (scaled_nonneg hm z l) (dilation_one hm z)
  rw [scaled_eq hm] at this
  exact (lt_max_iff.mp (hh.trans_le this)).resolve_right ha.not_gt

theorem scaled_small (hm : 0 ≤ M) (hd : dilation M z ≤ 2) {l : Fin V} {a : ℝ}
    (hh : scaled M z l < a/2) : z l < a := by
  have := mul_le_mul_of_nonneg_left hd (scaled_nonneg hm z l)
  rw [scaled_eq hm] at this
  linarith [le_max_left (z l) 0]

theorem active_replacement (hm : 0 ≤ M) (hc : ∀ l, c l ≤ M) (mask : Fin V → Bool)
    (hv : 1 ≤ dot c (scaled M z)) (ha : dot (replace M c mask) z = 1) :
    dot c (scaled M z) = 1 ∧ ∀ l, 0 < z l → replace M c mask l = c l := by
  have hs : ∑ l, minimum M c z l ≤ dot (replace M c mask) z :=
    Finset.sum_le_sum fun l _ => minimum_le hc mask l
  have hd := dilation_one hm z
  rw [sum_minimum hm,ha] at hs
  have he : dot c (scaled M z) = 1 := by nlinarith
  refine ⟨he,fun l hl => ?_⟩
  have eqn : ∑ l, minimum M c z l = ∑ l, replace M c mask l * z l := by
    rw [sum_minimum hm,he,sub_self,zero_mul,zero_add]
    exact ha.symm
  have ht := (Finset.sum_eq_sum_iff_of_le (fun l _ => minimum_le hc mask l)).mp eqn l (Finset.mem_univ _)
  simp only [minimum,max_eq_left hl.le,max_eq_right (neg_nonpos.mpr hl.le),mul_zero,sub_zero] at ht
  exact mul_right_cancel₀ hl.ne' ht.symm

theorem expanded_pinned {cuts : Finset (Values V)} (hm : 0 ≤ M) (hc : ∀ c ∈ cuts, ∀ l, c l ≤ M)
    (hz : Expanded cuts M z) {tol : ℝ} (ht : 0 ≤ tol)
    (pin : ∀ dir : Values V, (∀ l, z l ≤ tol → dir l = 0) →
      (∀ c ∈ cuts, ∀ mask, dot (replace M c mask) z = 1 → dot (replace M c mask) dir = 0) →
      dir = 0) : Pinned cuts (scaled M z) tol := by
  intro dir hs ha
  have small : ∀ l, z l ≤ tol → dir l = 0 := fun l hl =>
    hs l (le_of_not_gt fun hh => hl.not_gt (scaled_large hm ht hh))
  apply pin dir small
  intro c hh mask he
  have hv := (mem_region.mp ((expanded_iff hm hc).mp hz)).2 c hh
  obtain ⟨he,hr⟩ := active_replacement hm (hc c hh) mask hv he
  rw [← ha c hh he]
  change (∑ l, replace M c mask l * dir l) = ∑ l, c l * dir l
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : 0 < z l
  · rw [hr l hl]
  · rw [small l ((le_of_not_gt hl).trans ht),mul_zero,mul_zero]

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Tournament
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

namespace Arena

variable {X : Type} {k : ℕ} (game : Arena X k)

theorem order_or {a b : X} (hab : a ≠ b) : game.before a b ∨ game.before b a := by
  by_cases he : game.beats b a
  · exact .inr ⟨hab.symm,game.asym _ _ he⟩
  · exact .inl ⟨hab,he⟩

theorem chain [Finite X] (r : ℕ) (s : Set X) (hs : 2^r ≤ s.ncard) :
    ∃ l : List X, l.length = r+1 ∧ l.Pairwise game.before ∧ ∀ x ∈ l, x ∈ s := by
  have hn : s.Nonempty := nonempty_of_ncard_ne_zero (ne_of_gt ((by positivity : 0 < 2^r).trans_le hs))
  induction r generalizing s with
  | zero =>
    obtain ⟨a,ha⟩ := hn
    exact ⟨[a],rfl,by simp,by simpa⟩
  | succ r ih =>
    obtain ⟨a,ha⟩ := hn
    let left := {b ∈ s | game.before b a}
    let right := {b ∈ s | game.before a b}
    have sub : s ⊆ insert a (left ∪ right) := by
      intro b hb
      by_cases he : b = a
      · exact Or.inl he
      · exact Or.inr ((game.order_or he).imp (And.intro hb) (And.intro hb))
    have bound := (ncard_le_ncard sub).trans ((ncard_insert_le ..).trans
      (Nat.add_le_add_right (ncard_union_le left right) 1))
    rw [pow_succ] at hs
    have next : ∀ t : Set X, 2^r ≤ t.ncard →
        ∃ l : List X, l.length = r+1 ∧ l.Pairwise game.before ∧ ∀ x ∈ l, x ∈ t := by
      exact fun t ht => ih t ht (nonempty_of_ncard_ne_zero (ne_of_gt ((by positivity : 0 < 2^r).trans_le ht)))
    by_cases hh : 2^r ≤ left.ncard
    · obtain ⟨l,hl,hp,hm⟩ := next left hh
      refine ⟨l ++ [a],by simp [hl],List.pairwise_append.mpr ⟨hp,by simp,?_⟩,?_⟩
      · simpa using (show ∀ x ∈ l, game.before x a from fun x hx => (hm x hx).2)
      · intro x hx
        simp only [List.mem_append,List.mem_singleton] at hx
        exact hx.elim (fun hx => (hm x hx).1) (fun he => he.symm ▸ ha)
    · obtain ⟨l,hl,hp,hm⟩ := next right (by omega)
      refine ⟨a :: l,by simp [hl],List.pairwise_cons.mpr ⟨fun x hx => (hm x hx).2,hp⟩,?_⟩
      intro x hx
      exact (List.mem_cons.mp hx).elim (fun he => he.symm ▸ ha) (fun hx => (hm x hx).1)

end Arena

variable {X : Type} {q K delta : ℝ} {u : X → ℝ}

theorem Arena.select [Finite X] {r : ℕ} (game : Arena X (2^r))
    (hq : 0 < q) (hh : q ≤ 1/2) (hk : 0 ≤ K) (hsmall : q*(2*K) ≤ delta/2)
    (hu : ∀ x, u x ≤ K)
    (feas : ∀ l : List X, l.length = r+1 → l.Pairwise game.before → score q u l ≤ 0) :
    ∃ a, u a ≤ 0 ∧ (u a < -delta/2 → ∀ l : List X, l.Pairwise game.before → a ∈ l → score q u l < 0) := by
  let pos := {x | 0 < u x}
  have hb : pos.ncard < 2^r := by
    by_contra! hn
    obtain ⟨l,hl,hp,hm⟩ := game.chain r pos hn
    exact (feas l hl hp).not_gt (score_pos hq (by rintro rfl; simp at hl) hm)
  obtain ⟨a,ha,hd⟩ := game.dominate pos hb.le
  refine ⟨a,le_of_not_gt ha,fun hneg l hp hm => ?_⟩
  induction l with
  | nil => simp at hm
  | cons x l ih =>
    rw [score]
    rcases List.mem_cons.mp hm with rfl | hm
    · linarith [mul_le_mul_of_nonneg_left (score_le hq.le hh hk hu l) hq.le]
    · obtain ⟨hx,hp⟩ := List.pairwise_cons.mp hp
      have hle : u x ≤ 0 := le_of_not_gt (fun hh => (hx a hm).2 (hd x hh))
      exact add_neg_of_nonpos_of_neg hle (mul_neg_of_pos_of_neg hq (ih hp hm))

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Contest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {X : Type} {q K : ℝ}

namespace Bundles

variable {L V : ℕ} (code : Bundles L V)

theorem select {s : Fin L} {y : Values V} (hy : code.Identifies s y)
    {delta : ℝ} (hq : 0 < q) (hh : q ≤ 1/2) (hk : 0 ≤ K) (hsmall : q*(2*K) ≤ delta/2)
    (u : Fin L → Values V) (hu : ∀ t l, u t l ≤ K)
    (feas : ∀ e, code.bid q e (u e.1) ≤ 0)
    (tight : ∀ e, code.bid q e (u e.1) = 0 → ∀ l, code.member e l → y l = 0) :
    ∃ l, y l = 0 ∧ u s l ≤ 0 ∧ (u s l < -delta/2 →
      ∀ e, code.member e l → code.bid q e (u e.1) < 0) := by
  obtain ⟨⟨i,hi⟩,hf⟩ := hy
  let v := fun a => u s (code.label s i a)
  have hs : ∀ w, w.length = code.r+1 → w.Pairwise code.game.before → score q v w ≤ 0 :=
    fun w hl hp => feas (s,i,⟨⟨w,hl.le⟩,hl,hp⟩)
  obtain ⟨a,ha,hl⟩ := code.game.select hq hh hk hsmall (fun a => hu s (code.label s i a)) hs
  refine ⟨code.label s i a,hi a,ha,fun hn e hm => ?_⟩
  by_cases he : e.1 = s
  · obtain ⟨t,j,w⟩ := e
    change t = s at he
    subst t
    obtain ⟨b,hb,hab⟩ := hm
    obtain ⟨rfl,rfl⟩ := code.unique s _ _ _ _ hab
    exact hl hn _ w.property.2 hb
  · obtain ⟨l,hm,hn⟩ := hf e he
    exact lt_of_le_of_ne (feas e) (fun he => hn (tight e he l hm))

end Bundles
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Prices
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.dot_single _root_.OAI.Geometry.Hirsch.Layer.dot_zero _root_.OAI.Geometry.Hirsch.Layer.impulse.endpt _root_.OAI.Geometry.Hirsch.Layer.impulse.price _root_.OAI.Geometry.Hirsch.Layer.impulse.width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {L V : ℕ}

variable {code : Bundles L V} (par : Parameters code)

namespace SampleData

variable {par} (data : SampleData par)

variable {data} {z p : Values V}

theorem Prices.upper (hf : data.Prices z p) (s : Fin L) (l : Fin V) : data.u p s l ≤ par.upper := by
  have hh : -par.K ≤ p l / par.eps := (le_div_iff₀ par.epos).mpr (by simpa using hf.floor l)
  unfold u
  linarith [(data.range s).2]

theorem Prices.locked (hf : data.Prices z p) {l : Fin V} (hl : data.Locked p l) :
    z l ≤ par.tau := by
  obtain ⟨e,hm,he⟩ := hl
  have hu := par.tight e _ (hf.upper e.1) he l hm
  unfold u at hu
  have hh : p l / par.eps ≤ data.offset e.1 + par.lower := by linarith
  linarith [(div_le_iff₀ par.epos).mp hh,hf.link l,data.tightPrice e.1]

theorem Prices.pinned (hf : data.Prices z p) (hr : data.Rigid z p) :
    Pinned data.cuts (scaled par.M z) par.tau := by
  apply expanded_pinned par.Mpos.le data.bounded hf.coarse (par.mupos.le.trans par.small)
  intro dir hs ha
  refine hr.pin dir (fun l hl => hs l (hl.trans par.small)) ?_ (fun l hl => hs l (hf.locked hl)) ha
  intro l hl
  unfold cost at hl
  have hh : p l / par.eps ≤ par.lam/4-data.child := by linarith
  exact hs l (by linarith [(div_le_iff₀ par.epos).mp hh,hf.link l,data.lowPrice])

theorem Prices.select (hf : data.Prices z p) (hr : data.Rigid z p) :
    ∃ l, -par.delta ≤ data.cost p l ∧ data.cost p l ≤ -(3*par.lam/4) := by
  have hd := dilation_two par.Mpos.le data.shiftPos hf.lower data.shiftSmall
  have hv := (expanded_iff par.Mpos.le data.bounded).mp hf.coarse
  obtain ⟨y,hy,hsmall,hzero⟩ := data.near _ hv (hf.pinned hr)
  have ht : ∀ e, code.bid par.q e (data.u p e.1) = 0 → ∀ l, code.member e l → y l = 0 := by
    intro e he l hm
    apply hsmall l
    by_contra! hn
    exact (hf.locked ⟨e,hm,he⟩).not_gt (scaled_large par.Mpos.le (par.mupos.le.trans par.small) hn)
  obtain ⟨l,hl,hu,hs⟩ := code.select (data.identifies y hy) par.qpos par.qhalf par.upos.le par.qsmall
    (data.u p) hf.upper hf.contests ht
  have he : data.u p data.site l + data.cost p l = data.offset data.site + data.child := by
    unfold u cost
    ring
  refine ⟨l,by linarith [data.current.1],?_⟩
  by_contra! hn
  have hp := hr.second l hn
  have hz := hr.first l (scaled_small par.Mpos.le hd (hzero l hl))
  obtain ⟨e,hm,ht⟩ := hr.price l hz hp
  exact (hs (by linarith [data.current.2,par.lpos]) e hm).ne ht

end SampleData
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Motions
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.dot_single _root_.OAI.Geometry.Hirsch.Layer.dot_zero _root_.OAI.Geometry.Hirsch.Layer.impulse.endpt _root_.OAI.Geometry.Hirsch.Layer.impulse.price _root_.OAI.Geometry.Hirsch.Layer.impulse.width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer.SampleData

variable {L V : ℕ} {code : Bundles L V} {par : Parameters code}
  (data : SampleData par) (z p : Values V)

variable {data z p}

theorem Fixed.rigid (fix : data.Fixed z p) (hf : data.Prices z p) : data.Rigid z p := by
  classical
  have nonzero : ∀ l : Fin V, (Pi.single l 1 : Values V) ≠ 0 := by
    intro l he
    simpa using congrFun he l
  have blank : data.Motion z p 0 0 0 0 := by constructor <;> simp
  refine ⟨?_,?_,?_,?_⟩
  · intro dir hz hp hl hc
    exact (fix dir dir 0 0 ⟨fun l hh => ⟨hz l hh,rfl⟩,hc,blank.second,hp,hl,fun _ _ => rfl,
      blank.firstLink,blank.secondLink⟩).1
  · intro l hl
    by_contra! hn
    apply nonzero l
    have hm : data.Motion z p 0 0 (Pi.single l 1) 0 := {
      blank with
      first := fun j hj => ⟨rfl,by
        have : j ≠ l := by rintro rfl; exact hn.not_ge hj
        simp [this]⟩
      firstLink := fun j hj => by
        have : j ≠ l := by rintro rfl; exact hl.not_ge hj
        simp [this] }
    exact (fix _ _ _ _ hm).2.2.1
  · intro l hl
    by_contra! hn
    apply nonzero l
    have hm : data.Motion z p 0 0 0 (Pi.single l 1) := {
      blank with
      second := fun j hj => by
        have : j ≠ l := by rintro rfl; exact hl.not_ge hj
        simp [this]
      secondLink := fun j hj => by
        have : j ≠ l := by rintro rfl; exact hn.not_gt hj
        simp [this] }
    exact (fix _ _ _ _ hm).2.2.2
  · intro l hz hl
    by_contra hn
    apply nonzero l
    have hm : data.Motion z p 0 (Pi.single l 1) 0 0 := {
      blank with
      low := fun j hj => by
        have : j ≠ l := by rintro rfl; linarith [par.lpos]
        simp [this]
      locked := fun j hj => by
        have : j ≠ l := by rintro rfl; exact hn hj
        simp [this]
      priceLink := fun j hj => by
        have : j ≠ l := by intro he; subst j; linarith [hf.floor l,par.priceSmall]
        simp [this] }
    exact (fix _ _ _ _ hm).2.1

end OAI.Geometry.Hirsch.Layer.SampleData
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Route
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Forest

variable {I A : Type} {h : ℕ} (tree : Forest I A h)

theorem depth_card [Fintype I] (i : I) : tree.depth i + 1 ≤ Fintype.card I := by
  let f := fun k : Fin (tree.depth i + 1) => tree.node i k.val
  have hi : Function.Injective f := by
    intro a b he
    have hh := congrArg tree.depth he
    unfold f at hh
    rw [depth_node tree i (by omega),depth_node tree i (by omega)] at hh
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective f hi

end OAI.Geometry.Hirsch.Forest
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Propagation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {I : Type} {L V h B : ℕ} {code : Bundles L V}

namespace Network

variable {tree : Forest I (Fin V) h} (net : Network tree code)

theorem good_cons (j l tail) : net.Good ((j,l) :: tail) ↔
    (-(net.par j).delta ≤ net.cost j l ∧ net.cost j l < 0) ∧ net.Good tail := by
  simp [Good]

namespace Track

variable {net} {i : I} (out : net.Track i B)

theorem good_pos {k} (hk : k < tree.depth i) (hg : net.Good (tree.path (tree.node i k))) (b : Fin B) :
    0 < out.val k b := by
  rw [tree.step_node i hk,net.good_cons] at hg
  have hh := out.floor (k+1) hk b
  rw [out.step k hk] at hh
  have := nonneg_of_mul_nonneg_right hh (net.par _).epos
  linarith [hg.1.2]

theorem quick_pos (hg : net.Good (tree.path i)) {b : Fin B} (hr : 0 ≤ out.red b)
    (hf : out.red b ≤ out.val (tree.depth i) b) (hn : ¬out.Hit b) : 0 < out.val 0 b := by
  by_cases hh : 0 < tree.depth i
  · exact out.good_pos hh hg b
  · have he : tree.depth i = 0 := by omega
    rw [← he]
    exact hr.trans_lt (lt_of_le_of_ne hf (Ne.symm hn))

theorem next_safe {k : ℕ} (hk : k < tree.depth i) (b : Fin B)
    (hh : out.Safe k b ∨
      (net.Good (tree.path (tree.node i (k+1))) ∧
        (net.par (tree.node i (k+1))).lam/4 < net.cost (tree.node i (k+1)) (tree.path i)[k].2)) :
    out.Safe (k+1) b := by
  let j := tree.node i (k+1)
  let par := net.par j
  let cost := net.cost j (tree.path i)[k].2
  have edge := tree.step_node i hk
  have margin : 10 * par.delta < net.size (tree.node i k) := net.margin _ _ _ edge
  have size : net.size j = par.allow := net.internal _ (parent_bound edge)
  have step : ∀ b, out.val (k+1) b = par.eps * (cost + out.val k b) := out.step k hk
  have both : net.Good (tree.path j) ∧ -par.delta ≤ cost ∧
      (par.lam/4 < cost + out.val k b ∨ ¬out.Hit b) := by
    rcases hh with ⟨hg,hl,_⟩ | ⟨hg,hc⟩
    · rw [edge,net.good_cons] at hg
      have hc : -par.delta ≤ cost := hg.1.1
      exact ⟨hg.2,hc,hl.imp_left (fun hv => by linarith [par.lsmall,par.dpos])⟩
    · change par.lam/4 < cost at hc
      exact ⟨hg,by linarith [par.lpos,par.dpos],Or.inl (by linarith [out.floor k hk.le b])⟩
  refine ⟨both.1,both.2.2.imp_left (fun hv => ?_),fun d hbd => ?_⟩
  · rw [size,step,Parameters.allow,mul_div_assoc]
    exact mul_lt_mul_of_pos_left hv par.epos
  · rw [out.stepGap k hk,step,step,← mul_add]
    apply mul_lt_mul_of_pos_left _ par.epos
    change par.delta < _
    linarith [out.pair k hk.le b d hbd,out.gapLow k hk.le,both.2.1,par.dpos]

theorem safe_run (speed : ℕ → Fin B → ℝ) (price : I → Values V)
    (start : ∀ b, speed 0 b ≠ 0 → out.Safe 0 b)
    (moving : ∀ j l, price j l ≠ 0 → net.Good (tree.path j) ∧ (net.par j).lam/4 < net.cost j l)
    (step : ∀ k (hk : k < tree.depth i) b,
      let j := tree.node i (k+1)
      speed (k+1) b = price j (tree.path i)[k].2 + (net.par j).eps * speed k b) :
    ∀ k ≤ tree.depth i, ∀ b, speed k b ≠ 0 → out.Safe k b := by
  intro k
  induction k with
  | zero => exact fun _ => start
  | succ k ih =>
    intro hk b hn
    apply out.next_safe hk b
    by_cases he : speed k b = 0
    · rw [step k hk,he,mul_zero,add_zero] at hn
      exact .inr (moving _ _ hn)
    · exact .inl (ih (by omega) b he)

theorem safe_floor {k b} (hk : k ≤ tree.depth i) (hs : out.Safe k b) :
    out.val k b ≠ if k = tree.depth i then out.red b else 0 := by
  split
  · rename_i he
    subst k
    exact hs.2.1.elim (fun hl => ((out.raised b).trans_lt hl).ne') id
  · exact (out.good_pos (by omega) hs.1 b).ne'

end Track
end Network
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Outputs
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.dot_single _root_.OAI.Geometry.Hirsch.Layer.dot_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {B V h : ℕ}

variable (tree : Forest I (Fin V) h)

namespace impulse

variable (i : I) (b : Fin B) (w v f g : Values V)

theorem supported {usable : Set (Port I B V)} (hr : Ready usable b i) :
    impulse i b w v f g ∈ OAI.Geometry.Hirsch.supported usable := by
  rintro ⟨j,role,kind,l⟩ hn
  by_cases he : j = i
  · subst j
    cases role with
    | none => exact (hn (hr _).1).elim
    | some d =>
      have hh : d ≠ b := by rintro rfl; exact hn (hr _).2
      simp [impulse,hh]
  · simp [impulse,he]

theorem other {j : I} (hn : j ≠ i) (role : Option (Fin B)) (pos : Position V) :
    impulse i b w v f g (j,role,pos) = 0 := by cases pos; simp [impulse,hn]

theorem zero (he : impulse i b w v f g = 0) : w = 0 ∧ v = 0 ∧ f = 0 ∧ g = 0 := by
  refine ⟨funext fun l => ?_,funext fun l => ?_,funext fun l => ?_,funext fun l => ?_⟩
  · simpa using congrArg (W i l) he
  · simpa using congrArg (P i l) he
  · simpa using congrArg (terminal i b (false,l)) he
  · simpa using congrArg (terminal i b (true,l)) he

end impulse

theorem Silent.price {x : Space I B V} {i : I} (hs : Silent x i) (l : Fin V) : P i l x = 0 := by
  simp [P,W,hs none]

theorem Silent.quick {x : Space I B V} {i : I} (hs : Silent x i) (pos : Position V) (b : Fin B) :
    Layer.quick tree i pos b x = 0 := by
  unfold Layer.quick base
  split <;> simp [terminal,hs (some b)]
  split <;> simp [hs.price,W,hs none]

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Scene
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.dot_single _root_.OAI.Geometry.Hirsch.Layer.dot_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {L V h B : ℕ} {code : Bundles L V}
  {tree : Forest I (Fin V) h} {net : Network tree code} {b : Fin B}

namespace Scene

variable (scene : Scene net b)

theorem safe_start {i : I} (hg : net.Good (tree.path i)) (hn : i ∉ scene.hits) (pos : Position V)
    (other : ∀ d, d ≠ b → (scene.out i pos).gap 0 < (scene.out i pos).val 0 d) (d : Fin B) :
    (scene.out i pos).Safe 0 d := by
  let tr := scene.out i pos
  refine ⟨hg,?_,fun e he => ?_⟩
  · by_cases hd : d = b
    · exact .inr (fun hh => hn ⟨pos,hd ▸ hh⟩)
    · exact .inl ((tr.gapLow 0 (by omega)).trans_lt (other d hd))
  · by_cases hd : d = b
    · exact (other e (hd ▸ he.symm)).trans_le (le_add_of_nonneg_left (tr.floor 0 (by omega) d))
    · exact (other d hd).trans_le (le_add_of_nonneg_right (tr.floor 0 (by omega) e))

theorem stationary {i : I} {w v f g : Values V} (hg : net.Good (tree.path i))
    (hq : scene.Quiet (impulse i b w v f g) i)
    (low : ∀ l, net.cost i l ≤ (net.par i).lam/4 → v l = 0)
    (start : ∀ pos d, quick tree i pos d (impulse i b w v f g) ≠ 0 → (scene.out i pos).Safe 0 d) :
    scene.Stationary (impulse i b w v f g) := by
  let dir := impulse i b w v f g
  have silent : ∀ j ≠ i, Silent dir j := fun j hj => impulse.other _ _ _ _ _ _ hj
  constructor
  · intro j
    by_cases hj : j = i
    · exact hj.symm ▸ hq
    · exact .inl (silent j hj)
  · intro j pos
    apply Network.Track.safe_run _ _ (fun a l => P a l dir)
    · intro d hn
      by_cases he : j = i
      · subst j; exact start pos d hn
      · exact (hn ((silent j he).quick tree pos d)).elim
    · intro a l hn
      by_cases he : a = i
      · subst a
        exact ⟨hg,lt_of_not_ge (fun hh => hn ((impulse.price ..).trans (low l hh)))⟩
      · exact (hn ((silent a he).price l)).elim
    · intro k hk d
      exact output_next _ _ _ _ _ hk _

theorem fixed {usable : Set (Port I B V)} (he : scene.Extreme usable) {i : I}
    (hg : net.Good (tree.path i)) (hr : Ready usable b i) (hn : i ∉ scene.hits)
    (hi : tree.depth i < h) : (scene.data i hi).Fixed (scene.z i) (scene.p i) := by
  intro w v f g hm
  apply impulse.zero i b
  apply he _ (impulse.supported _ _ _ _ _ _ hr)
  have hpos : ∀ pos, 0 < (scene.out i pos).val 0 b := fun pos =>
    (scene.out i pos).quick_pos hg (scene.raised i pos b).1 (scene.raised i pos b).2
      (fun hh => hn ⟨pos,hh⟩)
  have low := hm.low
  have second := hm.second
  rw [scene.cost] at low second
  apply scene.stationary hg (.inr (.inl ⟨hi,w,v,f,g,hm,rfl,hpos⟩)) low
  rintro ⟨_ | _,l⟩ d hmove
  · apply scene.safe_start hg hn
    intro e he
    rw [scene.firstGap i hi]
    apply lt_of_lt_of_le _ (scene.first i hi l e he)
    by_contra! hh
    obtain ⟨hw,hf⟩ := hm.first l hh
    simp [quick,base,hi,hw,hf] at hmove
  · apply scene.safe_start hg hn
    intro e he
    rw [scene.secondGap i hi,Parameters.allow,mul_div_assoc]
    apply lt_of_lt_of_le _ (scene.second i hi l e he)
    apply mul_lt_mul_of_pos_left _ (net.par i).epos
    by_contra! hh
    have hv := low l (by linarith [(net.par i).lpos])
    have hg := second l (by linarith)
    simp [quick,base,hi,hv,hg] at hmove

theorem descent [NeZero V] {usable : Set (Port I B V)} (he : scene.Extreme usable) :
    tree.Descent usable b scene.hits := by
  refine ⟨net.Good,by simp [Network.Good],fun i hg hr hn => ?_⟩
  by_cases hi : tree.depth i < h
  · have hf := scene.feasible i hi
    obtain ⟨l,hl,hu⟩ := hf.select ((scene.fixed he hg hr hn hi).rigid hf)
    rw [scene.cost] at hl hu
    exact ⟨hi,l,(net.good_cons ..).mpr ⟨⟨hl,by linarith [(net.par i).lpos]⟩,hg⟩⟩
  · have hs : scene.Stationary (impulse i b 0 0 1 0) :=
      scene.stationary hg (.inr (.inr ⟨hi,1,rfl⟩)) (fun _ _ => rfl)
        (fun pos d _ => scene.safe_start hg hn pos (scene.leaf i hi pos) d)
    have hh := he _ (impulse.supported _ _ _ _ _ _ hr) hs
    exact (one_ne_zero (impulse.zero _ _ _ _ _ _ hh).2.2.1).elim

end Scene
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Panels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {L V h B N : ℕ} {code : Bundles L V}

namespace Panel

variable {i : I} (panel : Panel I B V i)

theorem silent {time : ℝ} {x dir : Space I B V} (hs : Silent dir i) : panel.Stops time x dir := by
  intro r _
  obtain ⟨b,hb⟩ := panel.localizes r
  exact hb _ (fun pos => ⟨hs none pos,hs (some b) pos⟩)

end Panel

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ModuleRows
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.tangent_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {L V h B N C : ℕ} {code : Bundles L V}
  {tree : Forest I (Fin V) h} {ep : Episodes N}

namespace Plan

variable (plan : Plan tree code ep B C)

theorem line_below (i : I) (k : ℕ) (s t : Probe N B) :
    plan.line i k s (plan.time t) ≤ plan.shift (tree.node i k) t := by
  unfold line
  split
  · subst k; simp [plan.root_shift]
  · exact plan.below ..

end Plan
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ModuleVertex
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.dot_single _root_.OAI.Geometry.Hirsch.Layer.dot_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer.Plan

open Forest

variable {I : Type} {L V h B N C : ℕ} {code : Bundles L V}
  {tree : Forest I (Fin V) h} {ep : Episodes N} {plan : Plan tree code ep B C}
  {t : Probe N B} {x : Space I B V} {a : Red I B V → ℝ}

namespace Feasible

variable (hf : plan.Feasible t a x)

include hf

theorem stops {dir : Space I B V} {i : I} (hs : hf.scene.Quiet dir i) :
    (plan.panel i).Stops (plan.time t) x dir := by
  rcases hs with hs | ⟨hi,w,v,f,g,hm,rfl,hp⟩ | ⟨hi,f,rfl⟩
  · exact (plan.panel i).silent hs
  · apply (plan.internal i hi t x (hf.panel i)).2.2.2
    · simpa only [scene,track,plan.value_internal t x i hi] using hp
    · simp only [scene,hi,↓reduceDIte] at hm
      exact hm
  · apply (plan.leaf i hi t x (hf.panel i)).2
    intro pos
    simpa [plan.value_leaf t x i hi] using hf.floor i pos 0 (by omega) t.2

theorem kills {dir : Space I B V} (hs : hf.scene.Stationary dir) (r : plan.Rows)
    (he : plan.coeff r x = plan.raised t a r) : plan.coeff r dir = 0 := by
  have safe : ∀ i pos k, k ≤ tree.depth i → ∀ d, output tree plan.eps i pos d k dir ≠ 0 →
      (hf.track i pos).Safe k d := hs.2
  rcases r with ⟨i,r⟩ | ⟨i,pos,b⟩ | ⟨i,pos,k,s,b,d⟩
  · exact hf.stops (hs.1 i) r he
  · by_contra hn
    have hh := (hf.track i pos).safe_floor le_rfl (safe i pos _ le_rfl b hn)
    simp only [track,↓reduceIte,value_root] at hh
    exact hh he
  · have hk : k.val ≤ tree.depth i := by omega
    have hl := plan.line_below i k s t
    by_cases hd : b = d
    · simp only [coeff,raised,rhs,hd,↓reduceIte] at he ⊢
      by_contra hn
      have hh := (hf.track i pos).safe_floor hk (safe i pos _ hk d hn)
      have hzero : plan.value t x i pos k d = 0 :=
        le_antisymm (by unfold value; linarith) (hf.floor _ _ _ hk _)
      apply hh
      change plan.value t x i pos k d = _
      rw [hzero]
      split
      · rename_i hr
        have ha := hf.scene.raised i pos d
        change 0 ≤ a (i,pos,d) ∧ a (i,pos,d) ≤ plan.value t x i pos (tree.depth i) d at ha
        rw [hr] at hzero
        exact le_antisymm ha.1 (ha.2.trans_eq hzero)
      · rfl
    · simp only [coeff,raised,rhs,hd,↓reduceIte,Line.add_apply,Line.smul_apply,Line.const_apply,
        LinearMap.add_apply] at he ⊢
      have bound : plan.value t x i pos k b + plan.value t x i pos k d ≤ plan.gap i pos k := by
        unfold value
        linarith
      have hb : output tree plan.eps i pos b k dir = 0 := by
        by_contra hn
        exact bound.not_gt ((safe i pos _ hk b hn).2.2 d hd)
      have hd' : output tree plan.eps i pos d k dir = 0 := by
        by_contra hn
        rw [add_comm] at bound
        exact bound.not_gt ((safe i pos _ hk d hn).2.2 b (Ne.symm hd))
      rw [hb,hd',add_zero]

end Feasible

theorem descent [Fintype I] [NeZero V] (plan : Plan tree code ep B C)
    (ha : ∀ i pos d, 0 ≤ a (i,pos,d) ∧ a (i,pos,d) ≤ plan.size (tree.node i (tree.depth i)))
    (usable : Set (Port I B V)) :
    let sys := plan.block.restriction usable (plan.raised t a)
    ∀ pt ∈ sys.body.extremePoints ℝ,
      tree.Descent usable t.2 {i | ∃ pos, plan.red i pos t.2 ∈ Subtype.val '' sys.active pt} := by
  intro sys pt hp
  obtain ⟨x,hx,he,hd⟩ := plan.block.extend_vertex hp
  let hf : plan.Feasible t a x := ⟨ha,hx⟩
  have extreme : hf.scene.Extreme usable := fun dir hs ht => hd dir hs (hf.kills ht)
  have hits : {i | ∃ pos, plan.red i pos t.2 ∈ Subtype.val '' sys.active pt} = hf.scene.hits := by
    rw [← he]
    ext i
    simp only [Scene.hits,Feasible.scene,Network.Track.Hit,Feasible.track,value_root,mem_ofPred_eq]
    rfl
  rw [hits]
  exact hf.scene.descent extreme

end OAI.Geometry.Hirsch.Layer.Plan
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ModuleSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {L V h B N C : ℕ} {code : Bundles L V}
  {tree : Forest I (Fin V) h} {ep : Episodes N}

theorem origin_bound (i : I) (pos : Position V) (b : Fin B) : (origin i pos b).ncard ≤ 3 :=
  (ncard_insert_le ..).trans (Nat.add_le_add_right ((ncard_insert_le ..).trans (by simp)) 1)

theorem origin_roles (i : I) (pos : Position V) (b : Fin B) {x : Port I B V} (hx : x ∈ origin i pos b) :
    x.1 = i ∧ (x.2.1 = none ∨ x.2.1 = some b) := by
  rcases hx with rfl | rfl | rfl <;> simp

theorem price_vanish {x : Space I B V} {i : I} {l : Fin V} (hz : ∀ y ∈ keys B (i,l), x y = 0) :
    W i l x = 0 ∧ P i l x = 0 := by
  have hw := hz (i,none,false,l) (by simp [keys])
  have hp := hz (i,none,true,l) (by simp [keys])
  simp [P,W,hw,hp]

theorem output_vanish (eps : I → ℝ) (i : I) (pos : Position V) (b : Fin B) {x : Space I B V}
    (hz : ∀ y ∈ origin i pos b ∪ tree.prices B i, x y = 0) (k : ℕ) :
    output tree eps i pos b k x = 0 := by
  induction k with
  | zero =>
    obtain ⟨hw,hp⟩ := price_vanish (fun y hy => hz y (.inl (.inr hy)))
    have ht := hz (i,some b,pos) (.inl (.inl rfl))
    simp only [output,quick,base,LinearMap.add_apply,terminal,LinearMap.proj_apply,ht,add_zero]
    split
    · split <;> assumption
    · rfl
  | succ k ih =>
    by_cases hk : k < tree.depth i
    · rw [output_next _ _ _ _ _ hk,ih,mul_zero,add_zero,tree.node_next i hk]
      apply And.right
      apply price_vanish
      intro y hy
      apply hz y
      exact .inr (mem_iUnion₂.mpr ⟨_,List.getElem_mem hk,hy⟩)
    · simpa [output,hk] using ih

namespace Plan

variable (plan : Plan tree code ep B C)

theorem support_of_vanish (r : plan.Rows) (s : Set (Port I B V))
    (hz : ∀ x, (∀ y ∈ s, x y = 0) → plan.coeff r x = 0) : plan.block.support r ⊆ s := by
  classical
  intro y hy
  by_contra hn
  apply hy
  apply hz
  intro j hj
  have : j ≠ y := fun he => hn (he ▸ hj)
  simp [this]

theorem red_support (i : I) (pos : Position V) (b : Fin B) :
    tree.Footprint b b i 3 (plan.block.support (plan.red i pos b)) := by
  refine ⟨origin i pos b,origin_bound ..,?_,plan.support_of_vanish _ _ (fun _ hz => output_vanish _ _ _ _ hz _)⟩
  intro x hx
  simpa [roles] using origin_roles i pos b hx

theorem support [NeZero V] (r : plan.Rows) :
    ∃ b d i, tree.Footprint b d i (6*V) (plan.block.support r) := by
  have hv := NeZero.pos V
  rcases r with ⟨i,r⟩ | ⟨i,pos,b⟩ | ⟨i,pos,k,t,b,d⟩
  · obtain ⟨b,hb⟩ := (plan.panel i).localizes r
    let f : Bool × Position V → Port I B V := fun y => (i,if y.1 then some b else none,y.2)
    refine ⟨b,b,i,range f,?_,?_,?_⟩
    · have hh := ncard_image_le (s := univ) (f := f)
      simp [Position] at hh
      omega
    · rintro _ ⟨⟨_ | _,pos⟩,rfl⟩ <;> simp [roles,f]
    · apply plan.support_of_vanish
      exact fun x hz => hb x (fun pos =>
        ⟨hz _ (.inl ⟨(false,pos),rfl⟩),hz _ (.inl ⟨(true,pos),rfl⟩)⟩)
  · obtain ⟨s,hs,hr,hh⟩ := plan.red_support i pos b
    exact ⟨b,b,i,s,by omega,hr,hh⟩
  · refine ⟨b,d,i,origin i pos b ∪ origin i pos d,?_,?_,?_⟩
    · exact (ncard_union_le ..).trans ((Nat.add_le_add (origin_bound ..) (origin_bound ..)).trans (by omega))
    · rintro x (hx | hx)
      · obtain ⟨he,hb⟩ := origin_roles _ _ _ hx
        exact ⟨he,hb.imp_right Or.inl⟩
      · obtain ⟨he,hd⟩ := origin_roles _ _ _ hx
        exact ⟨he,hd.imp_right Or.inr⟩
    · apply plan.support_of_vanish
      intro x hz
      have hb := output_vanish (tree := tree) plan.eps i pos b (fun y hy => hz y (hy.imp_left Or.inl)) k
      have hd := output_vanish (tree := tree) plan.eps i pos d (fun y hy => hz y (hy.imp_left Or.inr)) k
      simp only [coeff]
      split <;> simp [hb,hd]

end Plan
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ModuleBudget
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.tangent_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer.Plan

open Forest

variable {I : Type} [Fintype I] {L V h B N C : ℕ} {code : Bundles L V}
  {tree : Forest I (Fin V) h} {ep : Episodes N} (plan : Plan tree code ep B C)

theorem row_count (hn : 0 < N) (hb : 0 < B) (hm : 0 < Fintype.card I) :
    Fintype.card plan.Rows ≤ (C+4*V)*N*(B*Fintype.card I)^3 := by
  have hN : 1 ≤ N := hn
  let m := Fintype.card I
  have hp : Fintype.card (Σ i, (plan.panel i).Row) ≤ m*(C*N*B^2) := by
    rw [Fintype.card_sigma]
    simpa [m] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => plan.rows i)
  have hr : Fintype.card (Red I B V) = 2*V*B*m := by simp [Red,Position,m] <;> ring
  have hs : Fintype.card (Pairs tree N B) ≤ m*(2*V*m*(N*B)*B*B) := by
    simp only [Pairs,Fintype.card_sigma,Position,Probe,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    calc
      _ ≤ ∑ _ : I, 2*V*m*(N*B)*B*B := by
        apply Finset.sum_le_sum
        intro i _
        simp only [mul_assoc]
        gcongr
        exact tree.depth_card i
      _ = _ := by simp [m]
  have bm : 0 < m := hm
  have h₂ : B^2 ≤ B^3 := Nat.pow_le_pow_right hb (by decide)
  have h₃ : m^2 ≤ m^3 := Nat.pow_le_pow_right bm (by decide)
  have h₁ : m ≤ m^3 := Nat.le_self_pow (by decide) _
  have h₀ : B ≤ B^3 := Nat.le_self_pow (by decide) _
  change Fintype.card (_ ⊕ _ ⊕ _) ≤ (C+4*V)*N*(B*m)^3
  rw [Fintype.card_sum,Fintype.card_sum,hr]
  calc
    _ ≤ m*(C*N*B^2) + (2*V*B*m + m*(2*V*m*(N*B)*B*B)) := by gcongr
    _ = C*N*B^2*m + (2*V*1*B*m + 2*V*N*B^3*m^2) := by ring
    _ ≤ C*N*B^3*m^3 + (2*V*N*B^3*m^3 + 2*V*N*B^3*m^3) := by gcongr
    _ = _ := by ring

omit [Fintype I] in
theorem color_iff (r : plan.Rows) (i : I) (b : Fin B) :
    plan.color r = some (b,i) ↔ ∃ pos, r = plan.red i pos b := by
  constructor
  · rcases r with ⟨j,r⟩ | ⟨j,pos,d⟩ | ⟨j,p⟩
    · simp [color]
    · intro he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨pos,rfl⟩
    · simp [color]
  · rintro ⟨pos,rfl⟩; rfl

omit [Fintype I] in
theorem red_slack (i : I) (pos : Position V) (b : Fin B) (time : ℝ) (x : Space I B V) :
    plan.block.slack (plan.red i pos b) (time,x) = output tree plan.eps i pos b (tree.depth i) x := by
  simp [Blocking.slack,block,red,coeff,rhs,Line.const]

omit [Fintype I] in
theorem pair_slack (i : I) (pos : Position V) (s : Probe N B) (b d : Fin B) (hne : b ≠ d)
    (time : ℝ) (x : Space I B V) :
    plan.block.slack (plan.pair i pos (Fin.last _) s b d) (time,x) =
      plan.block.slack (plan.red i pos b) (time,x) + plan.block.slack (plan.red i pos d) (time,x)
        - plan.gap i pos (tree.depth i) := by
  rw [red_slack,red_slack]
  change plan.coeff _ x - plan.rhs _ time = _
  simp [pair,coeff,rhs,line,hne]

theorem anchor [NeZero N] [NeZero V] [Nonempty I] {eps : ℝ}
    (he : ∀ i, 6*eps ≤ plan.size i) (time : ℝ) (x : Space I B V)
    (hf : ∀ r, -(2*eps) < plan.block.slack r (time,x)) :
    {b | ∃ i pos, plan.block.slack (plan.red i pos b) (time,x) < 2*eps}.ncard ≤ 2*V*Fintype.card I := by
  classical
  let S := {b | ∃ i pos, plan.block.slack (plan.red i pos b) (time,x) < 2*eps}
  have hex : ∀ b, ∃ z : I × Position V, b ∈ S → plan.block.slack (plan.red z.1 z.2 b) (time,x) < 2*eps := by
    intro b
    by_cases hb : b ∈ S
    · obtain ⟨i,pos,hh⟩ := hb
      exact ⟨(i,pos),fun _ => hh⟩
    · exact ⟨Classical.arbitrary _,fun hh => (hb hh).elim⟩
  choose f hp using hex
  have hinj : InjOn f S := by
    intro b hb d hd heq
    by_contra hn
    obtain ⟨⟨i,pos⟩,hi⟩ := show ∃ z, f b = z from ⟨_,rfl⟩
    have h₁ := hp b hb
    have h₂ := hp d hd
    rw [hi] at h₁
    rw [← heq,hi] at h₂
    have h₃ := hf (plan.pair i pos (Fin.last _) (0,b) b d)
    rw [pair_slack _ _ _ _ _ _ hn] at h₃
    have h₄ := (he _).trans (plan.gap_low i pos le_rfl)
    dsimp only at h₁ h₂
    linarith
  simpa [S,Position,mul_comm] using ncard_le_ncard_of_injOn f (t := univ) (fun _ _ => mem_univ _) hinj

end OAI.Geometry.Hirsch.Layer.Plan
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ModulePlan
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.tangent_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

open Forest

namespace Plan

variable {client : Program} {A : Type} [Nonempty A] {L V h H B N C : ℕ} [NeZero V]
  {code : Bundles L V} {src : Forest client.Coord (Upgrade V A) (h+2*H)}
  {ep : Episodes N} (plan : Plan src.physical code ep B C)

theorem represented (b : Fin B) (rows : Set plan.Rows) :
    plan.paint.represented b rows = {i | ∃ pos, plan.red i pos b ∈ rows} := by
  ext i
  constructor
  · rintro ⟨r,hr,he⟩
    obtain ⟨pos,rfl⟩ := (plan.color_iff r i b).mp he
    exact ⟨pos,hr⟩
  · rintro ⟨pos,hp⟩
    exact ⟨plan.red i pos b,hp,rfl⟩

theorem perturb (t : Probe N B) (delta : plan.Rows → ℝ) :
    (plan.block.slice (plan.time t)).rhs + plan.paint.vary true delta =
      plan.raised t (fun r => delta (.inr (.inl r))) := by
  classical
  funext r
  change plan.rhs r (plan.time t) + plan.paint.vary true delta r = _
  rcases r with ⟨i,r⟩ | ⟨i,pos,b⟩ | ⟨i,pos,k,s,b,d⟩ <;>
    simp [Coloring.vary,paint,color,raised,rhs]

include plan in
theorem modules (hn : 0 < N) (hb : 0 < B) (hm : 0 < Fintype.card client.Coord) :
    Nonempty (src.Modules ep B (C+4*V)) := by
  classical
  let : NeZero N := ⟨hn.ne'⟩
  let : Nonempty client.Coord := Fintype.card_pos_iff.mp hm
  let tol := least plan.size / 6
  have ht : 0 < tol := by
    obtain ⟨i,he⟩ := least_attained plan.size
    unfold tol; rw [he]; exact div_pos (plan.size_pos i) (by norm_num)
  have hs : ∀ i, 6*tol ≤ plan.size i := fun i => by unfold tol; linarith [least_le plan.size i]
  refine ⟨{
    Row := plan.Rows, block := plan.block, paint := plan.paint, time := fun i b => plan.time (i,b),
    interior := fun i b => plan.interior (i,b), eps := tol, positive := ht,
    probe := ?_, anchor := ?_, groupBound := ?_, red := ?_, support := plan.support,
    rows := plan.row_count hn hb hm }⟩
  · intro delta hd i b usable
    rw [plan.perturb]
    intro sys pt hp
    rw [plan.represented]
    exact plan.descent (t := (i,b)) (a := fun r => delta (.inr (.inl r))) (fun j pos d =>
      ⟨(hd _).1,(hd _).2.le.trans ((show tol ≤ 6*tol by linarith).trans (hs _))⟩) usable pt hp
  · intro _ time _ x hx
    apply le_trans _ (plan.anchor hs time x hx)
    refine ncard_le_ncard ?_ (toFinite _)
    intro b hh
    change (plan.paint.represented _ _).Nonempty at hh
    rw [plan.represented] at hh
    exact hh
  · intro b i
    have he : plan.paint.group b i = range (fun pos => plan.red i pos b) := by
      ext r
      change plan.color r = some (b,i) ↔ _
      rw [plan.color_iff]
      exact exists_congr fun _ => eq_comm
    rw [he]
    simpa [Position] using ncard_image_le (s := univ) (f := fun pos => plan.red i pos b)
  · intro b i r hr
    obtain ⟨pos,rfl⟩ := (plan.color_iff r i b).mp hr
    exact plan.red_support i pos b

end Plan

theorem modules_of_plan (input : PlanTheorem) : ModuleTheorem := by
  intro rate
  obtain ⟨L,V,C,hL,hV,hr,code,hs⟩ := input rate
  let : NeZero V := ⟨hV.ne'⟩
  refine ⟨L,V,C+4*V,hL,hV,hr,by omega,fun h H hh A _ prog src hm B hb ep => ?_⟩
  obtain ⟨plan⟩ := hs h hh _ src.physical B hb ep
  exact plan.modules (by positivity) hb hm

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Carriers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Layer

variable {T : Type} {time : T → ℝ} {block : T → ℕ}

namespace Shift

variable {size : ℝ} (s : Shift time block size)

theorem supported : Supported time s.val := s.carrier.supported s.scalePos.le s.bendPos

theorem zero (hz : s.bend = 0) (t : T) (ht : block t = 0) : s.val t = 0 := by
  simp [value,hz,ht,line,s.carrier.zero]

end Shift
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Leaves
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter

namespace OAI.Geometry.Hirsch.Layer

open Forest

variable {I : Type} {B V N : ℕ} {ep : Episodes N}

namespace Times

variable (times : Times ep B)

theorem exists_times (ep : Episodes N) (B : ℕ) : Nonempty (Times ep B) := by
  let step := fun i => (ep.right i - ep.left i) / (B+1 : ℝ)
  have hp : ∀ i, 0 < step i := fun i => div_pos (sub_pos.mpr (ep.width i)) (by positivity)
  let time := fun t : Probe N B => ep.left t.1 + step t.1 * (t.2.val + 1)
  have hh : ∀ t, time t ∈ Ioo (ep.left t.1) (ep.right t.1) := by
    rintro ⟨i,b⟩
    have hb : (b.val : ℝ) < B := Nat.cast_lt.mpr b.isLt
    have he : step i * (B+1 : ℝ) = ep.right i - ep.left i := div_mul_cancel₀ _ (by positivity)
    dsimp only [time]
    constructor <;> nlinarith [hp i,Nat.cast_nonneg (α := ℝ) b.val]
  refine ⟨⟨time,hh,?_⟩⟩
  rintro ⟨i,b⟩ ⟨j,d⟩ he
  have ht : i = j := by
    rcases lt_trichotomy i j with hl | heq | hl
    · exact (((hh (i,b)).2.trans (ep.ordered hl)).trans (hh (j,d)).1).ne he |>.elim
    · exact heq
    · exact (((hh (j,d)).2.trans (ep.ordered hl)).trans (hh (i,b)).1).ne' he |>.elim
  subst j
  have hv : (b.val : ℝ) = d.val := by
    dsimp only [time] at he
    exact add_right_cancel (mul_left_cancel₀ (hp i).ne' (add_left_cancel he))
  exact congrArg (Prod.mk i) (Fin.ext (Nat.cast_injective hv))

end Times

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Levels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter

namespace OAI.Geometry.Hirsch.Layer

variable {I : Type} {N B L V C h : ℕ} {code : Bundles L V} {ep : Episodes N}
  (times : Times ep B)

namespace Level

variable [NeZero N] [NeZero B] [NeZero L] {k : ℕ}

variable {times}

variable (hh : 0 < h) (supply : ∀ k < h,
  Nonempty (Atlas code times.time (Times.group L (k+1)) (Times.site L k) C))

theorem follows (hk : k < h) :
    (tower (I := I) hh supply k hk.le).Follows (tower hh supply (k+1) hk) :=
  ((tower hh supply k hk.le).advance hk (Classical.choice (supply k hk))).choose_spec

end Level
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Layers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {I : Type} {L V h B C : ℕ} {code : Bundles L V}

theorem Interpolates.plan [NeZero L] [NeZero B] (input : Interpolates code C)
    (hh : 0 < h) (tree : Forest I (Fin V) h) (ep : Episodes (L^h)) :
    Nonempty (Plan tree code ep B (Plate.budget code C)) := by
  obtain ⟨times⟩ := Times.exists_times ep B
  have supply : ∀ k < h, Nonempty (Atlas code times.time (Times.group L (k+1)) (Times.site L k) C) := by
    intro k _
    apply input _ _ _ _ times.injective
    intro s t he hl
    apply times.group_ordered L k
    rw [← Times.link L k s,← Times.link L k t,he]
    exact Nat.add_lt_add_left hl _
  let level := fun k (hk : k ≤ h) => Level.tower (I := I) hh supply k hk
  let rank := fun i => h - tree.depth i
  have bound : ∀ i, rank i ≤ h := fun _ => Nat.sub_le ..
  let lev := fun i => level (rank i) (bound i)
  have pos : ∀ i, tree.depth i < h → 0 < rank i := fun _ hi => Nat.sub_pos_of_lt hi
  have next : ∀ i j l, tree.path i = (j,l) :: tree.path j → rank j = rank i + 1 := by
    intro i j l he
    have hi := tree.bounded i
    simp only [rank,Forest.depth,he,List.length_cons] at hi ⊢
    omega
  have adj : ∀ i j l, tree.path i = (j,l) :: tree.path j →
      (lev j).child = (lev i).shift.val ∧ 10*(lev j).par.delta < (lev i).size := by
    intro i j l he
    have ht := next _ _ _ he
    have hj := bound j
    have hi : rank i < h := by omega
    have hf := Level.follows (I := I) hh supply hi
    change (level (rank i + 1) hi).child = (lev i).shift.val ∧
      10*(level (rank i + 1) hi).par.delta < (lev i).size at hf
    have eqn : ∀ k (hk : k ≤ h), k = rank i + 1 →
        (level k hk).child = (lev i).shift.val ∧ 10*(level k hk).par.delta < (lev i).size := by
      rintro k hk rfl; exact hf
    exact eqn _ hj ht
  refine ⟨{
    time := times.time, interior := times.interior,
    panel := fun i => (lev i).panel i, rows := fun i => (lev i).count i,
    par := fun i => (lev i).par, shift := fun i => (lev i).shift.val,
    tangent := fun i => (lev i).shift.supported.line, touches := fun i => (lev i).shift.supported.touch,
    below := fun i => (lev i).shift.supported.below, root := ?_, margin := ?_,
    data := fun i hi => (lev i).data (pos i hi), child := ?_,
    leaf := fun i hi => (lev i).leaf (Nat.sub_eq_zero_of_le (le_of_not_gt hi)) i,
    internal := fun i hi => (lev i).internal (pos i hi) i }⟩
  · intro i hi t
    have ht : rank i = h := by simp [rank,hi]
    apply (lev i).shift.zero ((lev i).top ht)
    unfold Times.group
    rw [ht]
    exact Nat.div_eq_of_lt t.1.isLt
  · intro i j l he
    have hm := (adj _ _ _ he).2
    rw [(lev i).sizeEq] at hm
    by_cases hi : tree.depth i < h
    · simpa [hi,(pos i hi).ne'] using hm
    · have hz : rank i = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt hi)
      simpa [hi,hz] using hm
  · intro i j l he t
    rw [(lev j).childEq,(adj _ _ _ he).1]

theorem plan_of_layers (input : LayerTheorem) : PlanTheorem := by
  intro rate
  obtain ⟨L,V,C,hL,hV,hr,code,hi⟩ := input rate
  let : NeZero L := ⟨by omega⟩
  refine ⟨L,V,Plate.budget code C,hL,hV,hr,code,fun h hh I tree B hb ep => ?_⟩
  let : NeZero B := ⟨hb.ne'⟩
  exact hi.plan hh tree ep

theorem scheduler_of_layers (input : LayerTheorem) : SchedulerTheorem :=
  Forest.scheduler_of_modules (modules_of_plan (plan_of_layers input))

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_ProjectionRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {V : ℕ}

theorem dot_add (a b x : Values V) : dot (a+b) x = dot a x + dot b x := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem dot_scale (a : ℝ) (c x : Values V) : dot (a • c) x = a * dot c x := by
  simp [dot,mul_assoc,Finset.mul_sum]

theorem residual_mix (a b : ℝ) (r s : Halfspace V) (x : Values V) :
    residual (mix a b r s) x = a*residual r x + b*residual s x := by
  simp only [residual,mix,dot_add,dot_scale]
  ring

theorem join_size (rows : Finset (Halfspace V)) (v : Values V) :
    (joinRows rows v).card ≤ rows.card + rows.card^2 := by
  unfold joinRows
  apply (Finset.card_union_le ..).trans
  refine Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans ?_)
  rw [Finset.card_product,pow_two]
  exact Nat.mul_le_mul (Finset.card_filter_le ..) (Finset.card_filter_le ..)

theorem join_nonneg {rows : Finset (Halfspace V)} (v : Values V) (hn : ∀ r ∈ rows, 0 ≤ r.1) :
    ∀ r ∈ joinRows rows v, 0 ≤ r.1 := by
  simp only [joinRows,Finset.mem_union,Finset.mem_image,Finset.mem_product,Finset.mem_filter]
  rintro _ (⟨r,hr,rfl⟩ | ⟨⟨r,s⟩,⟨⟨hr,hneg⟩,⟨hs,hpos⟩⟩,rfl⟩)
  · exact hn r hr
  · exact fun l => add_nonneg (mul_nonneg hpos.le (hn r hr l))
      (mul_nonneg (neg_nonneg.mpr hneg.le) (hn s hs l))

theorem join_iff (rows : Finset (Halfspace V)) (v x : Values V) :
    x ∈ above (joinRows rows v) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ rows, t * residual r v ≤ residual r x := by
  classical
  constructor
  · intro hx
    have basic : ∀ r ∈ rows, min r.2 (dot r.1 v) ≤ dot r.1 x := fun r hr =>
      hx _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
    have both : ∀ r ∈ rows, ∀ s ∈ rows, residual r v < 0 → 0 < residual s v →
        0 ≤ residual s v * residual r x - residual r v * residual s x := by
      intro r hr s hs hl hu
      let q := mix (residual s v) (-residual r v) r s
      have hq : q ∈ joinRows rows v := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(r,s),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hr,hl⟩,Finset.mem_filter.mpr ⟨hs,hu⟩⟩,rfl⟩)
      have hh : 0 ≤ residual q x := sub_nonneg.mpr (hx q hq)
      rw [show q = mix _ _ _ _ from rfl,residual_mix] at hh
      linarith
    let ub := fun s : Option ↥rows => s.elim 1 (fun r =>
      if 0 < residual r.val v then residual r.val x / residual r.val v else 1)
    have nonneg : ∀ r ∈ rows, 0 ≤ residual r v → 0 ≤ residual r x := by
      intro r hr h
      exact sub_nonneg.mpr (by simpa [min_eq_left (sub_nonneg.mp h)] using basic r hr)
    refine ⟨least ub,⟨le_least ?_,least_le ub none⟩,fun r hr => ?_⟩
    · rintro (_ | s)
      · exact zero_le_one
      · unfold ub; simp only [Option.elim_some]; split
        · rename_i h; exact div_nonneg (nonneg s.val s.property h.le) h.le
        · exact zero_le_one
    · rcases lt_trichotomy (residual r v) 0 with hl | he | hu
      · have hv : residual r v ≤ residual r x := sub_le_sub_right
          (by simpa [min_eq_right (sub_nonpos.mp hl.le)] using basic r hr) _
        obtain ⟨s,hs⟩ := least_attained ub
        rw [hs]
        cases s with
        | none => simpa [ub] using hv
        | some s =>
          simp only [ub,Option.elim_some]
          split
          · rename_i hu
            rw [div_mul_eq_mul_div,div_le_iff₀ hu]
            linarith [both r hr s.val s.property hl hu]
          · simpa
      · rw [he,mul_zero]; exact nonneg r hr he.ge
      · apply (le_div_iff₀ hu).mp
        simpa [ub,hu] using least_le ub (some ⟨r,hr⟩)
  · rintro ⟨t,⟨ht,ht'⟩,hx⟩ r hr
    simp only [joinRows,Finset.mem_union,Finset.mem_image,Finset.mem_product,Finset.mem_filter] at hr
    rcases hr with ⟨s,hs,rfl⟩ | ⟨⟨q,s⟩,⟨⟨hq,hl⟩,⟨hs,hu⟩⟩,rfl⟩
    · have hh := hx s hs
      unfold residual at hh
      change min _ _ ≤ dot s.1 x
      rcases le_total s.2 (dot s.1 v) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    · apply sub_nonneg.mp
      change 0 ≤ residual (mix _ _ q s) x
      rw [residual_mix]
      dsimp only at hl hu ⊢
      linarith [mul_le_mul_of_nonneg_left (hx q hq) hu.le,
        mul_le_mul_of_nonneg_left (hx s hs) (neg_nonneg.mpr hl.le)]

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_UpperHull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {V : ℕ}

theorem upper_mem {s : Finset (Values V)} {v : Values V} (hv : v ∈ s) : v ∈ upperHull s :=
  ⟨v,subset_convexHull _ _ hv,le_rfl⟩

theorem upper_bound {s : Finset (Values V)} {x c : Values V} {a : ℝ}
    (hc : 0 ≤ c) (hs : ∀ y ∈ s, a ≤ dot c y) (hx : x ∈ upperHull s) : a ≤ dot c x := by
  obtain ⟨y,hy,hh⟩ := hx
  exact le_trans (convexHull_min hs ((convex_Ici a).linear_preimage (dot c)) hy) (dot_mono hc hh)

theorem upper_vertex {s : Finset (Values V)} {x : Values V} (hx : x ∈ (upperHull s).extremePoints ℝ) :
    x ∈ s := by
  obtain ⟨y,hy,hle⟩ := hx.1
  have he : y = x := by
    have hp : x ∈ openSegment ℝ y (x+x-y) := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
    apply (mem_extremePoints.mp hx).2 y ⟨y,hy,le_rfl⟩ (x+x-y) _ hp |>.1
    exact ⟨y,hy,fun l => by change y l ≤ x l + x l - y l; linarith [hle l]⟩
  subst y
  apply extremePoints_convexHull_subset (𝕜 := ℝ)
  exact mem_extremePoints.mpr ⟨hy,fun u hu v hv hh =>
    (mem_extremePoints.mp hx).2 u ⟨u,hu,le_rfl⟩ v ⟨v,hv,le_rfl⟩ hh⟩

theorem axis_mem (l : Fin V) : (Pi.single l 1,0) ∈ axes V := Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem axis_nonneg (l : Fin V) : (0 : Values V) ≤ Pi.single l 1 := by
  intro j; simp [Pi.single_apply]; split <;> norm_num

theorem Models.join {rows : Finset (Halfspace V)} {s : Finset (Values V)} (model : Models rows s)
    {v : Values V} (hv : 0 ≤ v) : Models (joinRows rows v) (insert v s) := by
  classical
  have hn := join_nonneg v model.nonneg
  refine ⟨?_,hn,Subset.antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hr
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨_,model.proj (axis_mem l),?_⟩
    simp [min_eq_left (show 0 ≤ v l from hv l)]
  · intro x hx
    obtain ⟨t,⟨ht,ht'⟩,hh⟩ := (join_iff ..).mp hx
    have ins : v ∈ convexHull ℝ (↑(insert v s) : Set (Values V)) := subset_convexHull _ _ (by simp)
    rcases ht'.eq_or_lt with rfl | ht'
    · refine ⟨v,ins,fun l => ?_⟩
      simpa [residual] using hh _ (model.proj (axis_mem l))
    · let y := (1-t)⁻¹ • (x - t • v)
      have hy : y ∈ above rows := by
        intro r hr
        have hb := hh r hr
        unfold residual at hb
        simp only [y,map_smul,map_sub,smul_eq_mul]
        rw [inv_mul_eq_div,le_div_iff₀ (sub_pos.mpr ht')]
        linarith
      obtain ⟨z,hz,hzy⟩ := model.body ▸ hy
      have hz' : z ∈ convexHull ℝ (↑(insert v s) : Set (Values V)) :=
        convexHull_mono (by simp) hz
      refine ⟨t • v + (1-t) • z,convex_convexHull ℝ _ ins hz' ht (by linarith) (by ring),fun l => ?_⟩
      have hb : z l ≤ (1-t)⁻¹ * (x l - t * v l) := hzy l
      rw [inv_mul_eq_div,le_div_iff₀ (sub_pos.mpr ht')] at hb
      change t * v l + (1-t)*z l ≤ x l
      linarith
  · intro x hx r hr
    apply upper_bound (hn _ hr) _ hx
    intro y hy
    suffices y ∈ above (joinRows rows v) from this _ hr
    apply (join_iff ..).mpr
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨1,by simp,by simp⟩
    · have he := model.body.symm ▸ upper_mem hy
      exact ⟨0,by simp,fun q hq => by rw [zero_mul]; exact sub_nonneg.mpr (he q hq)⟩

theorem costRows_mono (V : ℕ) : Monotone (costRows V) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right ..)

theorem upper_model (s : Finset (Values V)) (hs : ∀ v ∈ s, 0 ≤ v) :
    ∃ rows, Models rows s ∧ rows.card ≤ costRows V s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨insert (0,1) (axes V),⟨Finset.subset_insert ..,?_,?_⟩,?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact le_rfl
      · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hr
        exact axis_nonneg l
    · ext x
      simp [above,upperHull]
    · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans_eq (Fintype.card_fin _)) 1)
  | @insert v s hv ih =>
    obtain ⟨rows,hm,hc⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    refine ⟨_,hm.join (hs v (by simp)),?_⟩
    rw [Finset.card_insert_of_notMem hv,costRows]
    exact (join_size ..).trans (Nat.add_le_add hc (Nat.pow_le_pow_left hc _))

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_StateCuts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {V : ℕ}

theorem norm_iff (r : Halfspace V) (hr : 0 < r.2) (x : Values V) :
    1 ≤ dot (r.2⁻¹ • r.1) x ↔ r.2 ≤ dot r.1 x := by
  rw [dot_scale,inv_mul_eq_div,le_div_iff₀ hr,one_mul]

theorem dot_one_pos {c : Values V} (hn : 0 ≤ c) (hc : c ≠ 0) : 0 < dot c 1 := by
  have hex : ∃ l, 0 < c l := by
    by_contra! hh
    exact hc (le_antisymm hh hn)
  obtain ⟨l,hl⟩ := hex
  simp only [dot,LinearMap.coe_mk,AddHom.coe_mk,Pi.one_apply,mul_one]
  exact Finset.sum_pos' (fun j _ => hn j) ⟨l,Finset.mem_univ _,hl⟩

theorem Models.normalized {rows : Finset (Halfspace V)} {s : Finset (Values V)} (model : Models rows s)
    (hs : s.Nonempty) :
    (region (normalized rows)).body = upperHull s ∧
      ∀ c ∈ normalized rows, 0 ≤ c ∧ 0 < dot c 1 := by
  have he : (region (Layer.normalized rows)).body = above rows := by
    ext x
    rw [mem_region]
    constructor
    · intro hh r hr
      by_cases hp : 0 < r.2
      · apply (norm_iff r hp x).mp
        exact hh.2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hr,hp⟩))
      · have hle := dot_mono (model.nonneg r hr) (show 0 ≤ x from hh.1)
        rw [map_zero] at hle
        exact (le_of_not_gt hp).trans hle
    · intro hx
      refine ⟨fun l => ?_,fun c hc => ?_⟩
      · simpa using hx _ (model.proj (axis_mem l))
      · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hr
        exact (norm_iff r hp x).mpr (hx r hr)
  refine ⟨he.trans model.body,fun c hc => ?_⟩
  have hn : 0 ≤ c := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hr
    exact fun l => mul_nonneg (inv_nonneg.mpr hp.le) (model.nonneg _ hr l)
  refine ⟨hn,dot_one_pos hn (fun hz => ?_)⟩
  obtain ⟨x,hx⟩ := hs
  have hh := (mem_region.mp ((he.trans model.body).symm ▸ upper_mem hx)).2 c hc
  rw [hz,dot_zero] at hh
  linarith

theorem upper_cuts (s : Finset (Values V)) {K : ℕ} (hn : s.Nonempty) (hh : s.card ≤ K)
    (hs : ∀ v ∈ s, 0 ≤ v) :
    ∃ cuts : Finset (Values V), cuts.card ≤ costRows V K ∧
      (region cuts).body = upperHull s ∧ ∀ c ∈ cuts, 0 ≤ c ∧ 0 < dot c 1 := by
  obtain ⟨rows,hm,hb⟩ := upper_model s hs
  refine ⟨normalized rows,?_,hm.normalized hn⟩
  exact Finset.card_image_le.trans ((Finset.card_filter_le ..).trans (hb.trans (costRows_mono _ hh)))

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_StateSequence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {L V K k : ℕ} {code : Bundles L V}

theorem micro_bound (s : Fin L) (j : Fin k) : micro s j < L*(k+2) := by
  have hh := Nat.mul_le_mul_right (k+2) s.isLt
  unfold micro
  nlinarith [j.isLt]

theorem micro_lt {s t : Fin L} (hs : s < t) (i j : Fin k) : micro s i < micro t j := by
  have hh := Nat.mul_le_mul_right (k+2) hs
  unfold micro
  nlinarith [i.isLt]

namespace StateSequence

variable {q : ℝ} (seq : StateSequence code K k q)

include seq in
theorem power (n : ℕ) (hn : n ≠ 0) : Nonempty (StateSequence code K k (q^n)) := by
  classical
  let f := fun x : Values V => fun l => (x l)^n
  refine ⟨{
    states := fun j => (seq.states j).image f,
    count := fun j => Finset.card_image_le.trans (seq.count j),
    inhabited := fun j => (seq.inhabited j).image _,
    nonneg := ?_, identifies := ?_, merge := ?_ }⟩
  · intro j _ hx'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hx'
    exact fun l => pow_nonneg (seq.nonneg _ _ hx l) _
  · intro s i _ hx'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hx'
    simpa [Bundles.Identifies,f,hn] using seq.identifies s i x hx
  · intro j hj _ hx' _ hy'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z,hz,hh⟩ := seq.merge j hj x hx y hy
    refine ⟨f z,Finset.mem_image_of_mem _ hz,fun l => ?_⟩
    have hb := pow_le_pow_left₀ (seq.nonneg _ _ hz l) (hh l) n
    rw [mul_pow] at hb
    unfold f
    rcases le_total (x l) (y l) with hl | hl
    · simpa [max_eq_right hl,max_eq_right (pow_le_pow_left₀ (seq.nonneg _ _ hx l) hl n)] using hb
    · simpa [max_eq_left hl,max_eq_left (pow_le_pow_left₀ (seq.nonneg _ _ hy l) hl n)] using hb

theorem min_le (c : Values V) {j x} (hx : x ∈ seq.states j) : seq.minVal c j ≤ dot c x :=
  Finset.inf'_le _ hx

theorem min_attained (c : Values V) (j : ℕ) : ∃ x ∈ seq.states j, seq.minVal c j = dot c x :=
  Finset.exists_mem_eq_inf' _ _

theorem min_nonneg {c : Values V} (hc : 0 ≤ c) (j : ℕ) : 0 ≤ seq.minVal c j := by
  obtain ⟨x,hx,he⟩ := seq.min_attained c j
  rw [he,← map_zero (dot c)]
  exact dot_mono hc (seq.nonneg _ _ hx)

theorem min_merge {c : Values V} (hc : 0 ≤ c) (hq : 0 ≤ q) {j : ℕ} (hj : j+2 < L*(k+2)) :
    seq.minVal c (j+1) ≤ q * (seq.minVal c j + seq.minVal c (j+2)) := by
  obtain ⟨x,hx,he⟩ := seq.min_attained c j
  obtain ⟨y,hy,hf⟩ := seq.min_attained c (j+2)
  obtain ⟨z,hz,hh⟩ := seq.merge j hj x hx y hy
  have hb : z ≤ q • (x+y) := fun l => (hh l).trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (seq.nonneg _ _ hy l)) (le_add_of_nonneg_left (seq.nonneg _ _ hx l))) hq)
  simpa [he,hf,mul_add] using (seq.min_le c hz).trans (dot_mono hc hb)

theorem min_middle {c : Values V} (hc : 0 ≤ c) (hq : 0 ≤ q) (hhalf : q < 1/2)
    {i j m : ℕ} (h₁ : i < j) (h₂ : j < m) (hm : m < L*(k+2)) :
    seq.minVal c j ≤ 2*q*max (seq.minVal c i) (seq.minVal c m) := by
  let f := seq.minVal c
  obtain ⟨p,hp,ht⟩ := (Finset.Icc i m).exists_max_image f (by simp; omega)
  have bound : ∀ a, i ≤ a → a ≤ m → f a ≤ f p := fun a ha hb => ht a (Finset.mem_Icc.mpr ⟨ha,hb⟩)
  have interior : ∀ a, i < a → a < m → f a ≤ 2*q*f p := by
    intro a ha hb
    have hh := seq.min_merge hc hq (j := a-1) (by omega)
    rw [show a-1+1 = a by omega,show a-1+2 = a+1 by omega] at hh
    exact hh.trans (by
      change q*(f (a-1)+f (a+1)) ≤ _
      linarith [mul_le_mul_of_nonneg_left (bound (a-1) (by omega) (by omega)) hq,
        mul_le_mul_of_nonneg_left (bound (a+1) (by omega) (by omega)) hq])
  apply (interior j h₁ h₂).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases he : p = i
  · subst p; exact le_max_left ..
  by_cases he' : p = m
  · subst p; exact le_max_right ..
  have hp' := Finset.mem_Icc.mp hp
  have hh := interior p (by omega) (by omega)
  have hn : f p ≤ 0 := by nlinarith
  exact hn.trans ((seq.min_nonneg hc i).trans (le_max_left ..))

end StateSequence
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Interpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Layer

variable {T : Type} [Fintype T] {L V K : ℕ} {code : Bundles L V}
  {time : T → ℝ} {block : T → ℕ} {site : T → Fin L}

theorem rank_lt {s t : T} (h : time s < time t) : rank time s < rank time t := by
  apply ncard_lt_ncard _ (toFinite _)
  exact ssubset_iff_subset_ne.mpr ⟨fun _ hh => lt_trans hh h,fun he =>
    lt_irrefl (time s) (show s ∈ {x | time x < time s} from he.symm ▸ h)⟩

theorem index_lt (ho : ∀ s t, block s = block t → site s < site t → time s < time t)
    {s t : T} (he : block s = block t) (hh : time s < time t) :
    layerIndex time site s < layerIndex time site t := by
  rcases lt_trichotomy (site s) (site t) with hl | hl | hl
  · exact micro_lt hl _ _
  · unfold layerIndex micro; rw [hl]; exact Nat.add_lt_add_left (rank_lt hh) _
  · exact (hh.not_gt (ho _ _ he.symm hl)).elim

theorem spacing (hi : Function.Injective time) :
    ∃ A M : ℝ, 0 < A ∧ 1 ≤ M ∧ ∀ s t, s ≠ t → 1 < A*|time s-time t| ∧ 1+A*|time s-time t| ≤ M := by
  have ev : ∀ᶠ A : ℝ in atTop, ∀ s t, s ≠ t → 1 < A*|time s-time t| := by
    apply eventually_all.mpr; intro s
    apply eventually_all.mpr; intro t
    by_cases he : s = t
    · simp [he]
    · exact (eventually_big (abs_pos.mpr (sub_ne_zero.mpr (hi.ne he)))).mono fun _ h _ => h
  obtain ⟨A,ha,hs⟩ := ((eventually_gt_atTop 0).and ev).exists
  obtain ⟨M,hm⟩ := Finite.bddAbove_range (fun p : T × T => 1+A*|time p.1-time p.2|)
  exact ⟨A,max 1 M,ha,le_max_left ..,fun s t hn =>
    ⟨hs s t hn,(hm (mem_range_self (s,t))).trans (le_max_right ..)⟩⟩

omit [Fintype T] in
theorem minorant {A M : ℝ} (hi : Function.Injective time)
    (hspace : ∀ s t, s ≠ t → 1 < A*|time s-time t| ∧ 1+A*|time s-time t| ≤ M)
    (t : T) (d : T → ℝ) (hd : ∀ s, 0 ≤ d s)
    (hboth : ∀ s u, block s = block t → block u = block t → time s < time t → time t < time u →
      M < d s ∨ M < d u) :
    ∃ f : Line, f (time t) = 1 ∧ ∀ s, block s = block t → s ≠ t → f (time s) < d s := by
  by_cases hl : ∀ s, block s = block t → time s < time t → M < d s
  · refine ⟨⟨-A,1+A*time t⟩,by dsimp <;> ring,fun s hs hn => ?_⟩
    have hh := hspace s t hn
    change -A*time s+(1+A*time t) < _
    rcases lt_or_gt_of_ne (hi.ne hn) with h | h
    · rw [abs_of_neg (sub_neg.mpr h)] at hh
      linarith [hl s hs h,hh.2]
    · rw [abs_of_pos (sub_pos.mpr h)] at hh
      linarith [hd s,hh.1]
  · push Not at hl
    obtain ⟨u,hu,hlt,hlo⟩ := hl
    refine ⟨⟨A,1-A*time t⟩,by dsimp <;> ring,fun s hs hn => ?_⟩
    have hh := hspace s t hn
    change A*time s+(1-A*time t) < _
    rcases lt_or_gt_of_ne (hi.ne hn) with h | h
    · rw [abs_of_neg (sub_neg.mpr h)] at hh
      linarith [hd s,hh.1]
    · rw [abs_of_pos (sub_pos.mpr h)] at hh
      linarith [(hboth u s hu hs hlt h).resolve_left hlo.not_gt,hh.2]

theorem interpolation (input : ∀ k, 0 < k → Nonempty (StateSequence code K k (1/4))) :
    Interpolates code (costRows V K) := by
  intro T inst time block site hi ho
  obtain ⟨A,M,_,hm,hs⟩ := spacing hi
  have ht : Tendsto (fun n : ℕ => (1/4 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn,hq⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (eventually_small (a := 2*M) one_pos))).exists
  let q := (1/4 : ℝ)^n
  have hp : 0 < q := by unfold q; positivity
  have hl : 2*q*M < 1 := by unfold q; linarith
  have hh : q < 1/2 := by nlinarith
  obtain ⟨raw⟩ := input (Fintype.card T + 1) (by omega)
  obtain ⟨seq⟩ := raw.power n hn.ne'
  let idx := layerIndex time site
  choose cuts hc he hw using fun t => upper_cuts (seq.states (idx t))
    (seq.inhabited _) (seq.count _) (seq.nonneg _)
  refine ⟨⟨cuts,hc,hw,?_,?_⟩⟩
  · intro t y hy
    rw [he] at hy
    exact seq.identifies _ _ _ (upper_vertex hy)
  · intro t c hc
    let d := fun s => seq.minVal c (idx s)
    have hnon := (hw _ _ hc).1
    have hone : 1 ≤ d t := by
      obtain ⟨x,hx,hm⟩ := seq.min_attained c (idx t)
      have hv : x ∈ (region (cuts t)).body := (he t).symm ▸ upper_mem hx
      exact ((mem_region.mp hv).2 c hc).trans_eq hm.symm
    have hboth : ∀ s u, block s = block t → block u = block t → time s < time t → time t < time u →
        M < d s ∨ M < d u := by
      intro s u hs hu h₁ h₂
      have he : d t ≤ 2*q*max (d s) (d u) := seq.min_middle hnon hp.le hh
        (index_lt ho hs h₁) (index_lt ho hu.symm h₂) (micro_bound _ _)
      by_contra! hn
      exact hl.not_ge (hone.trans (he.trans (mul_le_mul_of_nonneg_left (max_le hn.1 hn.2) (by positivity))))
    obtain ⟨f,hf,hgap⟩ := minorant hi hs t d (fun _ => seq.min_nonneg hnon _) hboth
    refine ⟨f,hf,fun s hs hn => ⟨d s,hgap s hs hn,fun w hmem => ?_⟩⟩
    rw [he] at hmem
    exact upper_bound hnon (fun _ hx => seq.min_le c hx) hmem

theorem layers_of_numerical (input : NumericalLayers) : LayerTheorem := by
  intro rate
  obtain ⟨L,V,K,hL,hV,hr,code,hs⟩ := input rate
  exact ⟨L,V,costRows V K,hL,hV,hr,code,interpolation hs⟩

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Terms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer

namespace World

variable {X : Type} {n : ℕ} (w : World X n)

theorem full_free (n : ℕ) : (free n).Full := by
  refine ⟨fun j hj => ⟨(⟨j,hj⟩,.tip),rfl⟩,?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ hh
  change i.val+2 = j.val at hh
  refine ⟨(⟨i.val+1,by omega⟩,.fork a b),?_,?_,?_⟩
  · simp [free]; omega
  · simp [free,freeStep]
  · simp [free,freeStep,Fin.ext_iff]; omega

variable {w} {ok stop ok' stop' : X → Prop} {x : X} {d : Bool} {k : ℕ}

theorem Walk.good (hw : w.Walk ok stop x d k) : ok x := by cases hw <;> assumption

theorem Walk.mono (hw : w.Walk ok stop x d k) (ho : ∀ x, ok x → ok' x)
    (hs : ∀ x, stop x → stop' x) : w.Walk ok' stop' x d k := by
  induction hw with
  | done hg hl => exact .done (ho _ hg) (hs _ hl)
  | go hg hl hb _ ih => exact .go (ho _ hg) hl hb ih

theorem Walk.more (hw : w.Walk ok stop x d k) {m : ℕ} (hm : k ≤ m) : w.Walk ok stop x d m := by
  cases hw with
  | done hg hl => exact .done hg hl
  | go hg hl hb ht => exact .go hg hl (hb.trans hm) ht

theorem Walk.redirect (hw : w.Walk ok stop x d k) (e : Bool) : w.Walk ok stop x e (k+1) := by
  cases hw with
  | done hg hl => exact .done hg hl
  | go hg hl hb ht =>
    refine .go hg hl ?_ ht
    unfold turn at *
    split <;> omega

theorem Walk.append (hw : w.Walk ok stop x d k) {m : ℕ}
    (hs : ∀ x, stop x → ∀ d, w.Walk ok stop' x d m) : w.Walk ok stop' x d (k+m) := by
  induction hw with
  | done _ hl => exact (hs _ hl _).more (by omega)
  | go hg hl hb _ ih => exact .go hg hl (by omega) ih

theorem distance_lt (w : World X n) (x : X) (d : Bool) : distance n (w.layer x) d < n := by
  have := w.bound x
  unfold distance
  split <;> omega

theorem cost_step (hl : w.live x) {e : Bool} {m : ℕ} (hb : m + turn d e ≤ k) :
    cost n (w.layer (w.step x e)) e m < cost n (w.layer x) d k := by
  unfold cost
  by_cases he : d = e
  · subst e
    have hm := Nat.mul_le_mul_right n (show m ≤ k by simpa [turn] using hb)
    have h₁ := w.west x hl
    have h₂ := w.east x hl
    have h₃ := w.bound (w.step x true)
    cases d <;> simp only [distance,Bool.false_eq_true,↓reduceIte] <;> omega
  · have hm := Nat.mul_le_mul_right n (show m+1 ≤ k by simpa [turn,he] using hb)
    rw [add_mul,one_mul] at hm
    have := w.distance_lt (w.step x e) e
    omega

end World
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_PathSlack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer.World

variable {X : Type} {n V : ℕ} (w : World X n) (D : ℕ) (ok : Fin V → X → Prop)

theorem entry_le (x : X) (l : Fin V) (p : Mode D) : w.entry D ok x l p ≤ w.slack D ok x l := by
  unfold slack
  linarith [least_le (fun p => -w.entry D ok x l p) p]

theorem attained (x : X) (l : Fin V) : ∃ p, w.slack D ok x l = w.entry D ok x l p := by
  obtain ⟨p,hp⟩ := least_attained (fun p => -w.entry D ok x l p)
  exact ⟨p,by simp [slack,hp]⟩

theorem slack_nonneg (x : X) : 0 ≤ w.slack D ok x := by
  intro l
  obtain ⟨p,hp⟩ := w.attained D ok x l
  rw [hp]
  change 0 ≤ _
  unfold entry weight
  split <;> positivity

theorem slack_zero {x : X} {l : Fin V} (hn : ¬ok l x) : w.slack D ok x l = 0 := by
  obtain ⟨p,hp⟩ := w.attained D ok x l
  have hh : ¬w.Escape (ok l) x p.1 p.2 := fun he => hn he.good
  simp [hp,entry,hh]

theorem slack_pos {x : X} {l : Fin V} {d : Bool} (hw : w.Escape (ok l) x d D) :
    0 < w.slack D ok x l := by
  apply lt_of_lt_of_le _ (w.entry_le D ok x l (d,⟨D,by omega⟩))
  simp only [entry,hw,↓reduceIte,weight]
  positivity

theorem slack_merge {x : X} (hx : w.live x) (l : Fin V) :
    w.slack D ok x l ≤ (1/4 : ℝ) * max (w.slack D ok (w.step x false) l) (w.slack D ok (w.step x true) l) := by
  obtain ⟨⟨d,k⟩,he⟩ := w.attained D ok x l
  rw [he,entry]
  split
  · rename_i hw
    cases hw with
    | done _ hh => contradiction
    | @go _ _ e _ m _ _ hb ht =>
      have hm : m < D+1 := by have := k.isLt; omega
      let p : Mode D := (e,⟨m,hm⟩)
      have hs : weight D n (w.layer (w.step x e)) p ≤ w.slack D ok (w.step x e) l := by
        simpa [entry,p,ht] using w.entry_le D ok (w.step x e) l p
      have hc := cost_step hx hb
      calc
        _ ≤ (1/4 : ℝ) ^ (cost n (w.layer (w.step x e)) e m + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
        _ = (1/4 : ℝ) * weight D n (w.layer (w.step x e)) p := pow_succ' ..
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (hs.trans ?_) (by norm_num)
          cases e
          · exact le_max_left ..
          · exact le_max_right ..
  · exact mul_nonneg (by norm_num) ((w.slack_nonneg D ok _ l).trans (le_max_left ..))

theorem slack_mem (x : X) : w.slack D ok x ∈ dictionary V D n (w.layer x) := by
  classical
  have hh : ∀ l, ∃ m : Option (Mode D), m.elim 0 (weight D n (w.layer x)) = w.slack D ok x l := by
    intro l
    obtain ⟨p,hp⟩ := w.attained D ok x l
    rw [hp,entry]
    split
    · exact ⟨some p,rfl⟩
    · exact ⟨none,rfl⟩
  choose f hf using hh
  exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,funext hf⟩

theorem state_mem (x : X) : w.slack D ok x ∈ w.states D ok (w.layer x) := by
  classical
  exact Finset.mem_filter.mpr ⟨w.slack_mem D ok x,.inr ⟨x,rfl,rfl⟩⟩

theorem state_cases {j : ℕ} {y : Values V} (hy : y ∈ w.states D ok j) :
    n ≤ j ∧ y = 0 ∨ ∃ x, w.layer x = j ∧ w.slack D ok x = y := by
  classical
  exact (Finset.mem_filter.mp hy).2

theorem state_count (j : ℕ) : (w.states D ok j).card ≤ (2*(D+1)+1)^V := by
  classical
  unfold states
  apply (Finset.card_filter_le ..).trans
  unfold dictionary
  apply Finset.card_image_le.trans
  simp [Mode]

theorem state_nonempty (hf : w.Full) (j : ℕ) : (w.states D ok j).Nonempty := by
  classical
  by_cases hh : j < n
  · obtain ⟨x,rfl⟩ := hf.1 j hh
    exact ⟨_,w.state_mem D ok x⟩
  · refine ⟨0,Finset.mem_filter.mpr ⟨?_,.inl ⟨by omega,rfl⟩⟩⟩
    exact Finset.mem_image.mpr ⟨fun _ => none,Finset.mem_univ _,rfl⟩

theorem sequence {L k : ℕ} {code : Bundles L V} (w : World X (L*(k+2))) (hf : w.Full)
    (hi : ∀ s (i : Fin k) x, w.layer x = micro s i → code.Identifies s (w.slack D ok x)) :
    Nonempty (StateSequence code ((2*(D+1)+1)^V) k (1/4)) := by
  refine ⟨⟨w.states D ok,w.state_count D ok,w.state_nonempty D ok hf,?_,?_,?_⟩⟩
  · intro j y hy
    rcases w.state_cases D ok hy with ⟨_,rfl⟩ | ⟨x,_,rfl⟩
    · rfl
    · exact w.slack_nonneg D ok x
  · intro s i y hy
    rcases w.state_cases D ok hy with ⟨he,_⟩ | ⟨x,hx,rfl⟩
    · exact ((micro_bound s i).not_ge he).elim
    · exact hi _ _ _ hx
  · intro j hj u hu v hv
    obtain ⟨x,hx,rfl⟩ := (w.state_cases D ok hu).resolve_left (fun h => by omega)
    obtain ⟨y,hy,rfl⟩ := (w.state_cases D ok hv).resolve_left (fun h => by omega)
    obtain ⟨z,hz,h₁,h₂⟩ := hf.2 x y (by omega)
    have he : w.layer z = j+1 := by rw [← w.west z hz,h₁,hx]
    exact ⟨_,he ▸ w.state_mem D ok z,fun l => by simpa [h₁,h₂] using w.slack_merge D ok hz l⟩

end OAI.Geometry.Hirsch.Layer.World
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Emissions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Layer

variable {X A : Type} {L k V D : ℕ}

namespace World

variable (w : World X (L*(k+2)))

theorem site_micro {x : X} {s : Fin L} {j : Fin k} (hx : w.layer x = micro s j) : w.site x = s := by
  apply Fin.ext
  simp only [site,hx,micro,add_assoc]
  rw [mul_comm s.val, Nat.mul_add_div (by omega : 0 < k+2),Nat.div_eq_of_lt (by omega),add_zero]

theorem away_ne {t d x} (ha : w.Away t d x) : t ≠ w.site x := by
  cases d
  · exact ne_of_gt ha
  · exact ne_of_lt ha

theorem away_step {t d x} (ha : w.Away t d x) (hl : w.live x) : w.Away t d (w.step x d) := by
  cases d
  · have hh : w.site (w.step x false) ≤ w.site x :=
      Nat.div_le_div_right (by have := w.west x hl; omega)
    exact lt_of_le_of_lt hh ha
  · have hh : w.site x ≤ w.site (w.step x true) :=
      Nat.div_le_div_right (by have := w.east x hl; omega)
    exact lt_of_lt_of_le ha hh

end World

namespace Bundles

variable (code : Bundles L V)

variable {code} {w : World X (L*(k+2))} (sep : code.Separates) (p : w.Emissions code.idx D)

include sep in
theorem avoids_other {e : code.Contest} {l : Fin V} (hl : code.member e l)
    {x : X} (hn : p.emit x ≠ some e.2.1) : code.avoids p l x := by
  obtain ⟨a,_,ha⟩ := hl
  intro j hj b hb
  have he := sep.index _ _ _ _ _ _ (hb.trans ha.symm)
  exact hn (he ▸ hj)

include sep in
theorem avoids_escape (e : code.Contest) (d : Bool) :
    ∀ x, w.Away e.1 d x → ∃ l, code.member e l ∧ w.Escape (code.avoids p l) x d D := by
  apply w.induct
  intro x ih hx
  by_cases he : p.emit x = some e.2.1
  · obtain ⟨l,hl,ha⟩ := sep.separates e _ (w.away_ne hx)
    refine ⟨l,hl,(p.escape x _ he d).mono ?_ (fun _ h => h)⟩
    intro y hy
    by_cases hh : p.emit y = some e.2.1
    · intro j hj a
      rw [Option.some.inj (hj.symm.trans hh),hy hh]
      exact ha a
    · exact avoids_other sep p hl hh
  · by_cases hv : w.live x
    · obtain ⟨l,hl,hh⟩ := ih hv d (w.away_step hx hv)
      exact ⟨l,hl,.go (avoids_other sep p hl he) hv (by simp [World.turn]) hh⟩
    · obtain ⟨l,hl,_⟩ := sep.separates e _ (w.away_ne hx)
      exact ⟨l,hl,.done (avoids_other sep p hl he) hv⟩

include sep p in
theorem sequence (hw : w.Full) : Nonempty (StateSequence code ((2*(D+1)+1)^V) k (1/4)) := by
  apply World.sequence D (code.avoids p) w hw
  intro s j x hx
  obtain ⟨i,hi⟩ := p.micro s j x hx
  have he := w.site_micro hx
  refine ⟨⟨i,fun a => w.slack_zero D _ (fun hh => hh i hi a (by rw [he]))⟩,fun e hn => ?_⟩
  obtain ⟨d,hd⟩ : ∃ d, w.Away e.1 d x := by
    rw [← he] at hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · exact ⟨true,hh⟩
    · exact ⟨false,hh⟩
  obtain ⟨l,hl,hh⟩ := avoids_escape sep p e d x hd
  exact ⟨l,hl,(w.slack_pos D _ hh).ne'⟩

end Bundles
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Tags
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer

variable {X A : Type} [Fintype X] [Fintype A] {L b r : ℕ}

theorem numbering_injective : Function.Injective (numbering X) :=
  fun _ _ he => (Fintype.equivFin X).injective (Fin.ext he)

theorem evaluation_injective (f : Fin (r+1) → X) (hf : Function.Injective f)
    {y z : Digits r b} (he : ∀ j, evaluation y (f j) = evaluation z (f j)) : y = z := by
  let u := fun j => (numbering X (f j) : ℚ)
  have hu : Function.Injective u := Nat.cast_injective.comp (numbering_injective.comp hf)
  let M := Matrix.vandermonde u
  have hM : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hu)
  let lift := fun (a : Digits r b) j => ((a j).val : ℚ)
  have hv : ∀ a j, M.mulVec (lift a) j = evaluation a (f j) := by
    intro a j
    simp [M,u,lift,Matrix.mulVec,dotProduct,Matrix.vandermonde,evaluation]
  have hh : lift y = lift z := hM (funext fun j => by rw [hv,hv,he])
  exact funext fun j => Fin.ext (Nat.cast_injective (congrFun hh j))

theorem tag_separates (game : Arena X (2^r)) (hh : L ≤ b^(r+1)) :
    (tagCode A game hh).Separates := by
  let code := tagCode A game hh
  constructor
  · intro _ _ _ _ _ _ he
    exact congrArg Prod.fst ((Fintype.equivFin (Labels A X r b)).injective he)
  · rintro ⟨t,i,w⟩ s hn
    let word : List X := w.val.val
    have hl : word.length = r+1 := w.property.1
    have hd : word.Nodup := w.property.2.imp (fun h => h.1)
    let f := fun j : Fin (r+1) => word.get (Fin.cast hl.symm j)
    have hf : Function.Injective f := fun _ _ he => Fin.cast_injective _ (hd.get_inj_iff.mp he)
    have diff : ∃ j, evaluation (digits hh t) (f j) ≠ evaluation (digits hh s) (f j) := by
      by_contra! he
      exact hn ((digits hh).injective (evaluation_injective f hf he))
    obtain ⟨j,hj⟩ := diff
    refine ⟨code.label t i (f j),⟨f j,List.get_mem ..,rfl⟩,fun a he => ?_⟩
    have eqn := (Fintype.equivFin (Labels A X r b)).injective he
    have ha : a = f j := congrArg (fun z => z.2.1) eqn
    subst a
    exact hj (congrArg (fun z => z.2.2.val) eqn.symm)

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Palette
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer

theorem numerical_of_palette (input : PaletteTheorem) : NumericalLayers := by
  intro rate
  let r := 3*rate
  let X := Player (2^r)
  obtain ⟨b,D,hb,ht,hs⟩ := input (r+1) (by omega) (2*Fintype.card X*factor X r)
  let V := Fintype.card (Labels (Fin b) X r b)
  have he : V = b * (Fintype.card X * (factor X r * b)) := by simp [V]
  have hv : 0 < V := by
    have hi : 0 < Fintype.card X := Fintype.card_pos
    rw [he]
    unfold factor
    positivity
  have hh : 2*V ≤ b^3 := by
    calc
      _ = (2*Fintype.card X*factor X r)*b^2 := by rw [he]; ring
      _ ≤ b*b^2 := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
  have hr : (2*V)^rate ≤ b^(r+1) := by
    apply (Nat.pow_le_pow_left hh rate).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  let code := tagCode (Fin b) (arena (2^r)) (show b^(r+1) ≤ b^(r+1) from le_rfl)
  refine ⟨b^(r+1),V,(2*(D+1)+1)^V,hb.trans (Nat.le_self_pow (by omega) _),hv,hr,code,fun k hk => ?_⟩
  obtain ⟨p⟩ := hs k hk
  exact Bundles.sequence (tag_separates _ _) p (World.full_free _)

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Law
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.Law.mean_const _root_.OAI.Geometry.Hirsch.Layer.Law.mean_ind _root_.OAI.Geometry.Hirsch.Layer.Pins.cond_prob _root_.OAI.Geometry.Hirsch.Layer.Trial.Gates.mem_cuts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

namespace Law

variable {Ω I : Type} [Fintype Ω] (p : Law Ω)

theorem witness {e : Ω → Prop} (h : p.prob e < 1) : ∃ x, ¬e x := by
  by_contra! hn
  exact h.ne (p.certain hn)

variable [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]

theorem miss (n : ℕ) (e : Ω → Prop) :
    (p.copies n).prob (fun x => ∀ i, ¬e (x i)) ≤ Real.exp (-(n : ℝ)*p.prob e) := by
  have he := independent (fun _ : Fin n => p) (fun _ x => ¬e x)
  change (p.copies n).prob _ = _ at he
  rw [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin,neg_mul,← mul_neg,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (p.positive _)
  rw [p.neg]
  linarith [Real.add_one_le_exp (-p.prob e)]

omit [DecidableEq I] in
theorem hitting (n : ℕ) (e : I → Ω → Prop) (bound : ℝ)
    (he : ∀ i, bound ≤ p.prob (e i))
    (hn : Fintype.card I * Real.exp (-(n : ℝ)*bound) < 1) :
    ∃ x : Fin n → Ω, ∀ i, ∃ j, e i (x j) := by
  let bad := fun i (x : Fin n → Ω) => ∀ j, ¬e i (x j)
  have hb : ∀ i, (p.copies n).prob (bad i) ≤ Real.exp (-(n : ℝ)*bound) := fun i =>
    (p.miss n (e i)).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (he i) (by simp)))
  have hh := ((p.copies n).union bad).trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  obtain ⟨x,hx⟩ := (p.copies n).witness (hh.trans_lt hn)
  exact ⟨x,fun i => by by_contra! h; exact hx ⟨i,h⟩⟩

end Law
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Hitting
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.Law.mean_const _root_.OAI.Geometry.Hirsch.Layer.Law.mean_ind _root_.OAI.Geometry.Hirsch.Layer.Pins.cond_prob _root_.OAI.Geometry.Hirsch.Layer.Trial.Gates.mem_cuts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical Filter
open scoped Topology

namespace OAI.Geometry.Hirsch.Layer.Law

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (c : ℕ)

theorem many_samples (hc : 0 < c) :
    ∀ᶠ h : ℕ in atTop, ∃ sample, p.Hits c h sample := by
  have ht : Tendsto (fun h : ℕ => (h : ℝ) / (2 : ℝ)^h * Fintype.card Ω) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) (by norm_num)).mul_const
      (Fintype.card Ω : ℝ)
  filter_upwards [ht.eventually (eventually_lt_nhds zero_lt_one)] with h hh
  let I := {P : Fin h → Set Ω // ∀ i, (c : ℝ)⁻¹ ≤ p.prob (· ∈ P i)}
  let event := fun (P : I) (x : Fin h → Ω) => ∀ i, x i ∈ P.val i
  have he : ∀ P, (c : ℝ)⁻¹^h ≤ (p.copies h).prob (event P) := by
    intro P
    change _ ≤ (product _).prob (fun x => ∀ i, x i ∈ P.val i)
    rw [independent (fun _ : Fin h => p) (fun i x => x ∈ P.val i)]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => by positivity : ∀ i : Fin h,
      i ∈ Finset.univ → 0 ≤ (c : ℝ)⁻¹) (fun i _ => P.property i)
  have hn : Fintype.card I ≤ 2^(Fintype.card Ω*h) := by
    simpa [I,pow_mul] using Fintype.card_subtype_le (fun P : Fin h → Set Ω =>
      ∀ i, (c : ℝ)⁻¹ ≤ p.prob (· ∈ P i))
  have hpow : (Fintype.card Ω*h : ℕ) < (2 : ℝ)^h := by
    rw [div_mul_eq_mul_div,div_lt_one (by positivity)] at hh
    simpa [mul_comm] using hh
  have hmul : -(((2*c)^h : ℕ) : ℝ) * (c : ℝ)⁻¹^h = -(2 : ℝ)^h := by
    have hn : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    simp [neg_mul,mul_pow,hn]
  have hcnt : Fintype.card I * Real.exp (-(((2*c)^h : ℕ) : ℝ) * (c : ℝ)⁻¹^h) < 1 := by
    rw [hmul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    apply lt_of_le_of_lt _ (Real.exp_lt_exp.mpr hpow)
    calc
      _ ≤ (2 : ℝ)^(Fintype.card Ω*h) := by exact_mod_cast hn
      _ ≤ (Real.exp 1)^(Fintype.card Ω*h) := by gcongr; linarith [Real.add_one_le_exp 1]
      _ = _ := by rw [← Real.exp_nat_mul,mul_one]
  obtain ⟨sample,hs⟩ := (p.copies h).hitting ((2*c)^h) event _ he hcnt
  exact ⟨sample,fun P hp => hs ⟨P,hp⟩⟩

end OAI.Geometry.Hirsch.Layer.Law
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Grid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer.World

variable {X : Type} {n : ℕ} (w : World X n)

theorem blank_mono {a b : ℕ} (hab : a ∣ b) {x : X} (hx : w.Blank b x) : w.Blank a x :=
  hx.imp hab.trans hab.trans

theorem boundary {x : X} (hx : w.Blank n x) : ¬ w.live x := by
  intro hl
  have h₁ := w.west x hl
  have h₂ := w.east x hl
  have h₃ := w.bound (w.step x true)
  rcases hx with hx | hx <;> have := Nat.le_of_dvd (by omega) hx <;> omega

theorem blank_micro {L k : ℕ} {s : Fin L} {j : Fin k} {x : X} (hx : w.layer x = micro s j) :
    ¬w.Blank (k+2) x := by
  unfold Blank
  rw [hx,micro]
  simp only [add_assoc,Nat.dvd_iff_mod_eq_zero,Nat.mul_add_mod_self_right]
  rw [Nat.mod_eq_of_lt (by omega : 1+j.val < k+2),Nat.mod_eq_of_lt (by omega : 1+(j.val+1) < k+2)]
  omega

theorem spine (width : ℕ) (d : Bool) : ∀ x,
    w.Walk (fun y => w.block width y = w.block width x)
      (fun y => ¬w.live y ∨ w.Blank width y) x d 0 := by
  apply w.induct
  intro x ih
  by_cases hl : w.live x
  swap
  · exact .done rfl (.inl hl)
  by_cases hb : w.Blank width x
  · exact .done rfl (.inr hb)
  have ht := ih hl d
  rw [w.same_step hl hb d] at ht
  exact .go rfl hl (by simp [turn]) ht

theorem Walk.endpoint {w : World X n} {ok stop : X → Prop} {x d k} (hw : w.Walk ok stop x d k) :
    ∃ y, ok y ∧ stop y ∧ w.Walk ok (· = y) x d k := by
  induction hw with
  | done hg hl => exact ⟨_,hg,hl,.done hg rfl⟩
  | go hg hl hb _ ih =>
    obtain ⟨y,hy,hs,ht⟩ := ih
    exact ⟨y,hy,hs,.go hg hl hb ht⟩

theorem index_inj {width base : ℕ} [NeZero base] {x y : X}
    (hp : w.block (width*base) x = w.block (width*base) y)
    (hd : w.digit width base x = w.digit width base y) : w.block width x = w.block width y := by
  rw [parent,parent] at hp
  have hm : w.block width x % base = w.block width y % base := congrArg Fin.val hd
  exact (Nat.mod_add_div _ _).symm.trans (by rw [hp,hm,Nat.mod_add_div])

end OAI.Geometry.Hirsch.Layer.World
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Multiscale
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.Law.mean_const _root_.OAI.Geometry.Hirsch.Layer.Law.mean_ind _root_.OAI.Geometry.Hirsch.Layer.Pins.cond_prob _root_.OAI.Geometry.Hirsch.Layer.Trial.Gates.mem_cuts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer.World

variable {X Ω : Type} [Fintype Ω] {D base bits chance h k : ℕ} [NeZero base] [NeZero bits]
  {p : Law Ω} {w : World X (base^h*(k+2))}

theorem width_next (base k i : ℕ) : width base k (i+1) = width base k i * base := by
  simp only [width,pow_succ] <;> ring

namespace Hierarchy

variable (seq : Hierarchy w p chance D) (key : Address base bits) (x : X) (tuple : Fin h → Ω)

theorem distinguish (i : Fin h) (j : ℕ) (hj : j ≠ w.block (width base k i) x) :
    ∃ b, ∀ y, w.block (width base k (i.val+1)) y = w.block (width base k (i.val+1)) x →
      w.block (width base k i) y = j → w.read key i y b ≠ w.read key i x b := by
  classical
  let P := fun y => w.block (width base k (i.val+1)) y = w.block (width base k (i.val+1)) x ∧
    w.block (width base k i) y = j
  by_cases he : ∃ y, P y
  swap
  · exact ⟨0,fun y hp hs => (he ⟨y,hp,hs⟩).elim⟩
  obtain ⟨y,hp,hs⟩ := he
  have hn : w.read key i y ≠ w.read key i x := by
    intro hh
    rw [width_next] at hp
    exact hj (hs.symm.trans (w.index_inj hp (key.injective hh)))
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
  refine ⟨b,fun z _ hz => ?_⟩
  simpa only [read,digit,hz,hs] using hb

theorem from_blank (low : ℕ) (hl : low ≤ h) (y : X) (hy : w.Blank (width base k low) y)
    (he : w.block (width base k low) y = w.block (width base k low) x) :
    ∃ mask, ∀ d, w.Escape (seq.Excludes key x tuple mask low) y d ((h-low)*(D+1)) := by
  classical
  induction hl using Nat.decreasingInduction generalizing y with
  | self =>
    have hb := w.blank_mono (dvd_mul_left (k+2) (base^h)) hy
    exact ⟨fun _ => 0,fun _ => .done (.inl hb) (w.boundary hy)⟩
  | of_succ low hl ih =>
    let i : Fin h := ⟨low,hl⟩
    obtain ⟨j,hj,path⟩ := (seq i).path y hy (tuple i)
    have he' : w.block (width base k (low+1)) y = w.block (width base k (low+1)) x := by
      rw [width_next,parent,parent,he]
    obtain ⟨b,hb⟩ := distinguish key x i j (fun h => hj (h.trans he.symm))
    rw [← width_next] at path
    obtain ⟨z,hz,hs,hw⟩ := path.endpoint
    let rest := (h-(low+1))*(D+1)
    have more : ∃ mask, ∀ d, w.Escape (seq.Excludes key x tuple mask (low+1)) z d rest ∨ ¬w.live z := by
      rcases hs with hs | hs
      · exact ⟨fun _ => 0,fun _ => .inr hs⟩
      · obtain ⟨mask,hm⟩ := ih z hs (hz.1.trans he')
        exact ⟨mask,fun d => .inl (hm d)⟩
    obtain ⟨mask,hm⟩ := more
    let updated := Function.update mask i b
    let good := seq.Excludes key x tuple updated low
    have here : ∀ u, w.block (width base k (low+1)) u = w.block (width base k (low+1)) y ∧
        (tuple i ∈ (seq i).sets u → w.block (width base k low) u = j) → good u := by
      rintro u ⟨hp,hm⟩
      refine .inr ⟨i,le_rfl,?_⟩
      by_cases hu : tuple i ∈ (seq i).sets u
      · exact .inr (by simpa [updated] using hb u (hp.trans he') (hm hu))
      · exact .inl hu
    have later : ∀ u, seq.Excludes key x tuple mask (low+1) u → good u := by
      rintro u (hb | ⟨a,ha,hm⟩)
      · exact .inl hb
      · have hn : a ≠ i := by intro he; subst a; change low+1 ≤ low at ha; omega
        exact .inr ⟨a,by omega,by simpa [updated,hn] using hm⟩
    have endpath : ∀ u, u = z → ∀ d, w.Escape good u d rest := by
      rintro _ rfl d
      rcases hm d with ht | ht
      · exact ht.mono later (fun _ h => h)
      · exact .done (here _ hz) ht
    refine ⟨updated,fun d => ?_⟩
    have walk := (((hw.mono here (fun _ h => h)).redirect d).append endpath)
    apply walk.more
    unfold rest
    rw [show h-low = 1+(h-(low+1)) by omega,add_mul,one_mul]

theorem escape : ∃ mask, ∀ d, w.Escape
    (fun y => w.site y = w.site x ∨ seq.Excludes key x tuple mask 0 y) x d (h*(D+1)+1) := by
  obtain ⟨y,hy,hs,hw⟩ := (w.spine (k+2) false x).endpoint
  have more : ∃ mask, ∀ d, w.Escape (seq.Excludes key x tuple mask 0) y d (h*(D+1)) ∨ ¬w.live y := by
    rcases hs with hs | hs
    · exact ⟨fun _ => 0,fun _ => .inr hs⟩
    · obtain ⟨mask,hm⟩ := seq.from_blank key x tuple 0 (by omega) y (by simpa [width] using hs)
        (by simpa [width] using hy)
      exact ⟨mask,fun d => .inl (hm d)⟩
  obtain ⟨mask,hm⟩ := more
  let good := fun y => w.site y = w.site x ∨ seq.Excludes key x tuple mask 0 y
  have start : w.Walk good (· = y) x false 0 :=
    hw.mono (fun _ hh => .inl (Fin.ext hh)) (fun _ hh => hh)
  have finish : ∀ u, u = y → ∀ d, w.Escape good u d (h*(D+1)) := by
    rintro _ rfl d
    rcases hm d with ht | ht
    · exact ht.mono (fun _ hh => .inr hh) (fun _ hh => hh)
    · exact .done (.inl (Fin.ext hy)) ht
  exact ⟨mask,fun d => ((start.append finish).redirect d).more (by omega)⟩

end Hierarchy
end OAI.Geometry.Hirsch.Layer.World
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Primary
attribute [-simp] _root_.OAI.Geometry.Hirsch.Layer.Law.mean_const _root_.OAI.Geometry.Hirsch.Layer.Law.mean_ind _root_.OAI.Geometry.Hirsch.Layer.Pins.cond_prob _root_.OAI.Geometry.Hirsch.Layer.Trial.Gates.mem_cuts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Filter

namespace OAI.Geometry.Hirsch.Layer

namespace World

variable {X Ω : Type} [Fintype Ω] {D base bits chance h k : ℕ} [NeZero base] [NeZero bits]
  {p : Law Ω} {w : World X (base^h*(k+2))}

theorem Hierarchy.color (seq : Hierarchy w p chance D) (key : Address base bits) (hc : 0 < chance)
    {sample : Fin ((2*chance)^h) → Fin h → Ω} (hit : p.Hits chance h sample) :
    Nonempty (w.Emissions (Color chance bits h) (h*(D+1)+1)) := by
  classical
  have chooseTuple : ∀ x, ∃ j, ¬w.Blank (k+2) x → ∀ i, sample j i ∈ (seq i).sets x := by
    intro x
    by_cases hx : w.Blank (k+2) x
    · exact ⟨⟨0,by positivity⟩,fun hn => (hn hx).elim⟩
    obtain ⟨j,hj⟩ := hit (fun i => (seq i).sets x) (fun i =>
      (seq i).dense x (fun hh => hx (w.blank_mono (dvd_mul_left ..) hh)))
    exact ⟨j,fun _ => hj⟩
  choose idx hidx using chooseTuple
  choose mask hmask using fun x => seq.escape key x (sample (idx x))
  let color : X → Color chance bits h := fun x =>
    (idx x,fun i => (mask x i,w.read key i x (mask x i)))
  let emit := fun x => if w.Blank (k+2) x then none else some (color x)
  have emits : ∀ x i, emit x = some i → ¬w.Blank (k+2) x ∧ color x = i := by
    intro x i
    by_cases hx : w.Blank (k+2) x <;> simp [emit,hx]
  refine ⟨⟨emit,fun s j x hx => ⟨color x,by simp [emit,w.blank_micro hx]⟩,fun x i hi d => ?_⟩⟩
  apply (hmask x d).mono _ (fun _ hh => hh)
  intro y hy he
  obtain ⟨hn,hy'⟩ := emits y _ he
  have same : color y = color x := hy'.trans (emits x _ hi).2.symm
  rcases hy with hy | hy | ⟨j,_,hh⟩
  · exact hy
  · exact (hn hy).elim
  · have hj : idx y = idx x := congrArg Prod.fst same
    have he := congrFun (congrArg Prod.snd same) j
    obtain ⟨hm,hv⟩ := Prod.mk.inj he
    rcases hh with hh | hh
    · exact (hh (hj ▸ hidx y hn j)).elim
    · rw [hm] at hv
      exact (hh hv).elim

theorem Emissions.map {X A B : Type} {L k D : ℕ} {w : World X (L*(k+2))}
    (col : w.Emissions A D) (f : A ↪ B) : Nonempty (w.Emissions B D) := by
  refine ⟨⟨fun x => (col.emit x).map f,?_,?_⟩⟩
  · intro s j x hx
    obtain ⟨a,ha⟩ := col.micro s j x hx
    exact ⟨f a,by simp [ha]⟩
  · intro x b hb d
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
    apply (col.escape x a ha d).mono _ (fun _ hh => hh)
    intro y hy he
    obtain ⟨c,hc,he⟩ := Option.map_eq_some_iff.mp he
    exact hy (f.injective he ▸ hc)

end World

theorem palette_of_primary (input : PrimaryLemma) : PaletteTheorem := by
  intro m hm threshold
  obtain ⟨b,bits,chance,D,hb,hbits,hc,hkey,hsize,Ω,inst,p,hs⟩ := input m hm
  let : NeZero (b^m) := ⟨by positivity⟩
  let : NeZero bits := ⟨hbits.ne'⟩
  let key : World.Address (b^m) bits :=
    (Fin.castLEEmb (by simpa using hkey : b^m ≤ Fintype.card (Fin bits → Bool))).trans
      (Fintype.equivFin _).symm.toEmbedding
  obtain ⟨h,hh,sample,hit⟩ := ((eventually_gt_atTop threshold).and (p.many_samples chance hc)).exists
  have hbig : h < b^h := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)
  refine ⟨b^h,h*(D+1)+1,by omega,by omega,fun k hk => ?_⟩
  have he : (b^h)^m = (b^m)^h := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [he]
  let w := World.free ((b^m)^h*(k+2))
  let seq : World.Hierarchy w p chance D := fun i =>
    Classical.choice (hs _ _ w _ ((show 3 ≤ k+2 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))))
  obtain ⟨col⟩ := seq.color key hc hit
  have hcard : Fintype.card (World.Color chance bits h) ≤ b^h := by
    simpa [World.Color,mul_pow] using Nat.pow_le_pow_left hsize h
  exact col.map ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard))

theorem numerical_of_primary (input : PrimaryLemma) : NumericalLayers :=
  numerical_of_palette (palette_of_primary input)

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Stages
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName _root_.OAI.Geometry.Hirsch.Layer.Dials.histories
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Stage

open Coins

variable {I Bit : Type} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {raw fresh : coin.Raw I} {n : ℕ} {w : Board I n} {tag : Stamp Bit I} {k : ℕ} {u : Dials}
  {rule : Rules raw} {old mid q : w.Round} {d : Bool}
  (G : Stage tag u k rule old d) (v : u.Valid) (hk : k < u.h)
  (foil : ∀ j : Fin u.J, Foil coin tag (k+1) raw.pins.rate u.L (price u.t j))
  (hf : tag.Fresh fresh k) (hz : fresh.rate = u.z)

theorem final_path (hn : n ≤ u.a^(k+1)) {g : I} {x : Table Bit}
    (hp : g ∈ (screened u k rule old d).pass x) :
    ∃ j l, ¬w.live j ∧ old.Trip Set.univ g j (flat (u.D k).step) l ∧
      ∀ i ∈ l, i ∈ (screened u k rule old d).pass x → w.place i = w.place g := by
  have hb := ((Rules.mem ..).mp hp).2.2.2.1
  obtain ⟨l,⟨j,he,ht⟩,hh⟩ := Stamp.available rule u.tests hb
  have same : ∀ i, w.place i / u.a^(k+1) = 0 := fun i => Nat.div_eq_of_lt ((w.num_lt true i).trans_le hn)
  have hi : w.place j ∈ w.home (u.a^(k+1)) g := (same j).trans (same g).symm
  exact ⟨j,l,(he.resolve_right fun h => h.1 hi).2,ht.widen (Set.subset_univ _),hh⟩

end OAI.Geometry.Hirsch.Layer.Board.Stage
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Growth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch.Layer.Growth

theorem zero (r : ℕ) : E r 0 = 1 := by simp [E]

theorem one (r : ℕ) : E r 1 = (2 : ℝ)^r := by
  rw [E,mul_one,Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem nat (r k : ℕ) : (((2^r)^k : ℕ) : ℝ) = E r k := by
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← one,pow,one_mul]

theorem le_one (r : ℕ) {x : ℝ} (h : x ≤ 0) : E r x ≤ 1 := (mono r h).trans_eq (zero r)

theorem dominates {x y : ℝ} (h : x < y) (c : ℝ) :
    ∀ᶠ r : ℕ in atTop, c * E r x < E r y := by
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have gt : 1 < Real.exp (Real.log 2*(y-x)) := Real.one_lt_exp_iff.mpr (mul_pos logpos (sub_pos.mpr h))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt gt).eventually (eventually_gt_atTop c)] with r hr
  rw [← Real.exp_nat_mul,← mul_assoc] at hr
  exact (mul_lt_mul_of_pos_right hr (pos r x)).trans_eq ((mul r (y-x) x).trans (by rw [sub_add_cancel]))

namespace Order

variable {f g : ℕ → ℝ} {x y : ℝ}

theorem base (x : ℝ) : Order (fun r => E r x) x :=
  ⟨1,one_pos,Eventually.of_forall (fun r => by simp [abs_of_pos (pos r x)])⟩

theorem const (c : ℝ) : Order (fun _ => c) 0 :=
  ⟨|c|+1,by positivity,Eventually.of_forall (fun r => by simp [zero])⟩

theorem up (h : Order f x) (hh : x ≤ y) : Order f y := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,h.mono fun r hr => hr.trans (mul_le_mul_of_nonneg_left (mono r hh) hc.le)⟩

theorem prod (h : Order f x) (hh : Order g y) : Order (fun r => f r*g r) (x+y) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,hh⟩ := hh
  refine ⟨c*d,mul_pos hc hd,?_⟩
  filter_upwards [h,hh] with r hr hr'
  rw [abs_mul,← mul,mul_mul_mul_comm]
  exact mul_le_mul hr hr' (abs_nonneg _) (mul_nonneg hc.le (pos r x).le)

theorem scale (h : Order f x) (c : ℝ) : Order (fun r => c*f r) x :=
  ((const c).prod h).up (by simp)

theorem add (h : Order f x) (hh : Order g x) : Order (fun r => f r+g r) x := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,hh⟩ := hh
  refine ⟨c+d,add_pos hc hd,?_⟩
  filter_upwards [h,hh] with r hr hr'
  rw [add_mul]; exact (abs_add_le ..).trans (add_le_add hr hr')

theorem power (h : Order f x) (k : ℕ) : Order (fun r => f r^k) (x*k) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c^k,pow_pos hc _,?_⟩
  filter_upwards [h] with r hr
  rw [abs_pow,← pow,← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hr _

theorem lt (h : Order f x) (hh : x < y) : ∀ᶠ r : ℕ in atTop, f r < E r y := by
  obtain ⟨c,_,h⟩ := h
  filter_upwards [h,dominates hh c] with r hr hr'
  exact ((le_abs_self _).trans hr).trans_lt hr'

theorem identity (x : ℝ) (hx : 0 < x) : Order (fun r => (r : ℝ)) x := by
  have h : 0 < Real.log 2*x := mul_pos (Real.log_pos (by norm_num)) hx
  refine ⟨(Real.log 2*x)⁻¹,inv_pos.mpr h,Eventually.of_forall fun r => ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _),inv_mul_eq_div,le_div_iff₀ h]
  unfold E; rw [mul_assoc]
  linarith [Real.add_one_le_exp ((r : ℝ)*(Real.log 2*x))]

end Order

end OAI.Geometry.Hirsch.Layer.Growth
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Calibration
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName _root_.OAI.Geometry.Hirsch.Layer.Dials.histories
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch.Layer.Growth

namespace Plan

variable (p : Plan)

theorem two : (2 : ℝ) ≤ p.K := Nat.cast_le.mpr p.enough

theorem large : 100*(p.K : ℝ) ≤ p.T := by
  have h := Nat.le_mul_of_pos_right (100*p.K) (by positivity : 0 < 3^p.K)
  exact_mod_cast (show 100*p.K ≤ p.T by unfold T exponent; omega)

theorem aval (r : ℕ) : ((p.dial r).a : ℝ) = E r 1 := by simp [dial,one]
theorem umax (r : ℕ) : (p.dial r).U = E r (1-p.T) := by
  rw [Dials.U,p.aval]; exact mul ..
theorem end_test (r : ℕ) : (p.dial r).tests.value (p.dial r).K = E r (-100*p.K) := by
  simp [dial,thresholds]
theorem lambda (r : ℕ) (x : ℝ) : Real.exp (x*(p.dial r).L) = E r (x/p.N) := by
  unfold dial E; congr 1; ring
theorem neg_lambda (r : ℕ) : Real.exp (-(p.dial r).L) = E r (-1/p.N) := by
  simpa using p.lambda r (-1)

theorem start (r : ℕ) : (p.dial r).U ≤ (p.dial r).tests.value 0 := by
  rw [p.umax]
  apply mono
  simp only [T,exponent,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.sub_zero]
  linarith

theorem order_loss : Order (fun r => (p.dial r).loss) (-(p.T : ℝ)-20*p.K) := by
  exact (((Order.base (-32*p.K)).scale (p.K+1)).prod (Order.base (3-p.T))).up (by linarith [p.two])

theorem order_key : Order (fun r => (p.dial r).key) (-(p.T : ℝ)-20*p.K) := by
  have h := (Order.const 1).add ((Order.base (-32*p.K)).up (by linarith [p.two]))
  exact (h.prod (Order.base (-2*p.T))).up (by linarith [p.large,p.two])

theorem order_beta : Order (fun r => (p.dial r).beta) (-2*p.T-10*p.K) :=
  (((Order.base (3-p.T)).scale 2).prod ((p.order_key.add p.order_loss).scale p.K)).up (by linarith [p.two])

theorem order_err : Order (fun r => (p.dial r).err) (-(p.T : ℝ)-2*p.K) := by
  have hf : Order (fun r => Board.Ledger.factor (p.dial r).a p.h) 2 := by
    have h := (Order.base 1).scale 4
    have hh := (((h.prod h).scale p.h).scale 9).up (by norm_num : (1 : ℝ)+1 ≤ 2)
    have hsum := ((Order.const 1).up (by norm_num : (0 : ℝ) ≤ 2)).add hh
    simpa only [Board.Ledger.factor,Board.Ledger.Box,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_ofNat,aval] using hsum
  exact ((hf.power p.K).prod (Order.base (-(p.T : ℝ)-4*p.K))).up (by linarith)

theorem order_error (k : ℕ) : Order (fun r => (p.dial r).error k) (-(p.T : ℝ)-1) := by
  have hK : (p.K : ℝ) ≠ 0 := by linarith [p.two]
  have h : Order (fun r => (p.dial r).U) (1-p.T) := by simp only [umax]; exact Order.base _
  have hh := (h.scale ((p.dial 0).capacity k)).prod ((Order.base (-4/p.K)).power p.K)
  exact (hh.up (by rw [div_mul_cancel₀ _ hK]; linarith)).add
    ((p.order_loss.scale (p.K+1)).up (by linarith [p.two]))

theorem small (k : ℕ) : ∀ᶠ r : ℕ in atTop,
    let u := p.dial r
    2*u.p + u.error k + u.err + u.K*u.p*u.M ≤ u.t/4 := by
  have h := Order.base (-2*(p.T : ℝ))
  have h' : -2*(p.T : ℝ) ≤ -(p.T : ℝ)-1 := by linarith [p.large,p.two]
  have lhs := (((h.up h').scale 2).add (p.order_error k)).add (p.order_err.up (by linarith [p.two]))
  have rhs := (h.scale p.K).prod (Order.base (3-p.T))
  have sum := (lhs.add (rhs.up (by linarith [p.large,p.two]))).scale 4
  filter_upwards [sum.lt (show -(p.T : ℝ)-1 < -(p.T : ℝ) by linarith)] with r hr
  change 4*(2*(p.dial r).p + (p.dial r).error k + (p.dial r).err + (p.dial r).K*(p.dial r).p*(p.dial r).M) < (p.dial r).t at hr
  dsimp only <;> linarith

theorem comparisons : ∀ᶠ r : ℕ in atTop, let u := p.dial r
    3*u.beta < u.theta^2 ∧ u.key+u.loss ≤ u.theta ∧ u.err ≤ u.t/32 := by
  have hb := (p.order_beta.scale 3).lt (y := (-(p.T : ℝ)-4*p.K)*2) (by linarith [p.two])
  have hl := (p.order_key.add p.order_loss).lt (y := -(p.T : ℝ)-4*p.K) (by linarith [p.two])
  have he := (p.order_err.scale 32).lt (y := -(p.T : ℝ)) (by linarith [p.two])
  filter_upwards [hb,hl,he] with r hb hl he
  refine ⟨?_,hl.le,?_⟩
  · change _ < E r _ ^ 2
    rw [pow,Nat.cast_ofNat]; exact hb
  · change 32*(p.dial r).err < (p.dial r).t at he
    linarith

end Plan
end OAI.Geometry.Hirsch.Layer.Growth
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Valid
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName _root_.OAI.Geometry.Hirsch.Layer.Dials.histories
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch.Layer.Growth.Plan

variable (p : Plan)

theorem bounds (k : ℕ) : ∀ᶠ r : ℕ in atTop, let u := p.dial r
    u.capacity k*u.U ≤ u.gamma*u.M ∧
    u.capacity k*(u.tests.value u.K+(u.K*(u.D k).max+(u.D k).step+1)*u.p) ≤ u.gamma*u.A := by
  let c : ℝ := (p.dial 0).capacity k
  let b : ℝ := p.K*((p.dial 0).D k).max+((p.dial 0).D k).step+1
  have h := dominates (show 1-(p.T : ℝ) < -1+(3-p.T) by linarith) c
  have h' := ((Order.base (-100*p.K)).add
    (((Order.base (-2*p.T)).scale b).up (by linarith [p.large,p.two]))).scale c
  filter_upwards [h,h'.lt (y := -1+(-32*p.K)) (by linarith [p.two])] with r h h'
  dsimp only
  rw [umax,end_test]
  rw [← mul] at h h'
  exact ⟨h.le,h'.le⟩

theorem reliable (k : ℕ) (hk : k ≤ p.h) : ∀ᶠ r : ℕ in atTop, let u := p.dial r
    u.gamma ≤ u.margin k^u.K - 2*u.K*u.cost (k+1) := by
  have hN : (0 : ℝ) < p.N := Nat.cast_pos.mpr p.npos
  have gap : (-1 : ℝ) < (-8/p.N*k)*p.K := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ hN]
    simp only [N,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    have hh : (k : ℝ) ≤ p.h := Nat.cast_le.mpr hk
    nlinarith [p.two,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg p.K : (0 : ℝ) ≤ p.K)]
  have cost := (((Order.base (-100*p.K)).scale (1+4^p.K)).scale (↑(k+1) : ℝ)).scale (2*p.K)
  have hh := ((Order.base (-1)).add (cost.up (by linarith [p.two]))).lt gap
  filter_upwards [hh] with r hh
  dsimp only; rw [le_sub_iff_add_le,Dials.margin,p.lambda,pow,pow,Dials.cost,p.end_test]
  exact hh.le

theorem contract : ∀ᶠ r : ℕ in atTop, let u := p.dial r
    u.K*Real.exp (-u.L) ≤ 1/2 ∧ (u.K*Real.exp (-u.L))^u.cycles ≤ u.t/2 := by
  have hN : (0 : ℝ) < p.N := Nat.cast_pos.mpr p.npos
  have h := (Order.base (-1/p.N)).scale p.K
  have low := (h.scale 2).lt (div_neg_of_neg_of_pos (by norm_num) hN)
  have gap : (-1/(p.N : ℝ))*p.rounds < -(p.T : ℝ) := by
    rw [rounds,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ hN.ne']
    push_cast <;> linarith
  filter_upwards [low,((h.power p.rounds).scale 2).lt gap] with r hl hh
  rw [zero] at hl
  dsimp only; rw [p.neg_lambda]
  change p.K*E r _ ≤ 1/2 ∧ (p.K*E r _)^p.rounds ≤ E r (-p.T)/2
  constructor <;> linarith

theorem bins (r : ℕ) (hr : 0 < r) : (p.dial r).M < price (p.dial r).t (p.dial r).J := by
  have he : (2 : ℝ)^(4*r+2) = E r 4 * 4 := by
    rw [pow_add,Nat.mul_comm 4 r,pow_mul,← one,pow]; norm_num
  change E r (3-p.T) < E r (-p.T)/4 * 2^(4*r+2)
  rw [he,show E r (-p.T)/4 * (E r 4*4) = E r (-p.T)*E r 4 by ring,mul]
  apply Real.exp_lt_exp.mpr
  apply mul_lt_mul_of_pos_left (by linarith)
  exact mul_pos (Nat.cast_pos.mpr hr) (Real.log_pos (by norm_num))

theorem valid : ∀ᶠ r : ℕ in atTop, (p.dial r).Valid := by
  have hrel := Filter.eventually_all_finite (Set.finite_le_nat p.h) |>.mpr (fun k hk => p.reliable k hk)
  have hbounds := Filter.eventually_all_finite (Set.finite_lt_nat p.h) |>.mpr (fun k _ => p.bounds k)
  have hsmall := Filter.eventually_all_finite (Set.finite_lt_nat p.h) |>.mpr (fun k _ => p.small k)
  filter_upwards [eventually_gt_atTop 0,hrel,hbounds,hsmall,p.comparisons,p.contract] with r hr hrel hb hs he hc
  refine ⟨p.enough,?_,pos ..,mono _ ?_,le_one _ ?_,pos ..,le_one _ ?_,?_,(pos ..).le,
    (pos ..).le,pos ..,pos ..,p.start r,hrel,hb,he.1,he.2.1,he.2.2,p.bins r hr,hs,hc.1,hc.2⟩
  · exact Nat.le_self_pow hr.ne' 2
  · linarith [p.large,p.two]
  · exact neg_nonpos.mpr (Nat.cast_nonneg _)
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)
  · change 0 ≤ (r : ℝ)*Real.log 2/p.N
    positivity

end OAI.Geometry.Hirsch.Layer.Growth.Plan
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Sizing
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName _root_.OAI.Geometry.Hirsch.Layer.Dials.histories
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch.Layer

namespace Growth.Plan

variable (p : Plan)

theorem count : ∀ᶠ r : ℕ in atTop, 2*((p.dial r).count : ℝ) ≤ E r 1 := by
  let x := 1/((p.h : ℝ)+1)
  have pos : 0 < x := by unfold x; positivity
  have gap : x*p.h < 1 := by
    unfold x; rw [div_mul_eq_mul_div,div_lt_one (by positivity)]; linarith
  have h := ((Order.identity x pos).scale 4).add ((Order.const 3).up pos.le)
  have hh := (((h.scale (2^p.h)).power p.h).scale 2).lt gap
  filter_upwards [hh] with r hr
  simp only [Dials.count,dial,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  rw [show (4 : ℝ)*r+2+1 = 4*r+3 by ring]; exact hr.le

theorem bits : ∀ᶠ r : ℕ in atTop, 4*(r*p.h) ≤ 2^r := by
  have h := ((Order.identity (1/2) (by norm_num)).scale (4*p.h)).lt (y := 1) (by norm_num)
  filter_upwards [h] with r hr
  rw [one] at hr
  exact_mod_cast (show (4 : ℝ)*(r*p.h) ≤ 2^r by linarith)

theorem final_rate {m : ℕ} (hm : 0 < m) (r : ℕ) :
    let p := forMoves m hm
    (p.dial r).rate p.h = E r (-4*p.T) := by
  let p := forMoves m hm
  have he : (p.h : ℝ) = 32*p.T*m := by simp [p,forMoves,T]
  have hk : (p.K : ℝ) = 64*m := by simp [p,forMoves]
  have hpos : (m : ℝ) ≠ 0 := by positivity
  change E r (-2*p.T)*E r (-4/p.K)^p.h = E r (-4*p.T)
  rw [pow,mul,he,hk]; congr 1; field_simp <;> ring

end Growth.Plan

theorem Dials.choose (m : ℕ) (hm : 0 < m) :
    ∃ (u : Dials) (b bits chance : ℕ), u.Valid ∧ 2 ≤ b ∧ 0 < bits ∧ 0 < chance ∧
      b^m = u.a^u.h ∧ b^m ≤ 2^bits ∧ (2*chance)*(bits*2) ≤ b ∧
      2*(u.count : ℝ) ≤ chance*u.gamma*(u.rate u.h)^2 := by
  let p := Growth.Plan.forMoves m hm
  obtain ⟨r,hr,hv,hc,hbits⟩ := ((eventually_gt_atTop 0).and (p.valid.and (p.count.and p.bits))).exists
  let u := p.dial r
  have hT : 0 < p.T := by unfold Growth.Plan.T Growth.exponent; omega
  have hh : p.h = 32*p.T*m := rfl
  have he : ((2^r)^(32*p.T))^m = (2^r)^p.h := by rw [hh,pow_mul (2^r) (32*p.T) m]
  refine ⟨u,(2^r)^(32*p.T),r*p.h,(2^r)^(12*p.T),hv,?_,by rw [hh]; positivity,by positivity,he,?_,?_,?_⟩
  · exact (Nat.le_self_pow hr.ne' 2).trans (Nat.le_self_pow (by omega) _)
  · rw [he,pow_mul]
  · calc
      _ = (2^r)^(12*p.T)*(4*(r*p.h)) := by ring
      _ ≤ (2^r)^(12*p.T)*2^r := Nat.mul_le_mul_left _ hbits
      _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by positivity) (by omega)
  · apply hc.trans
    change Growth.E r 1 ≤ (((2^r)^(12*p.T) : ℕ) : ℝ)*Growth.E r (-1)*((p.dial r).rate p.h)^2
    rw [Growth.Plan.final_rate hm r,Growth.nat,Growth.pow,Growth.mul,Growth.mul]
    apply Growth.mono
    change 1 ≤ (↑(12*p.T) : ℝ) + -1 + -4*p.T*↑(2 : ℕ)
    push_cast
    linarith [p.two,p.large]

end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Stock
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Dials

variable (u : Dials)

theorem phase_lt (a : u.Ticket) : u.phase a < 2*u.h := by
  have := a.1.isLt; unfold phase; split <;> omega

end OAI.Geometry.Hirsch.Layer.Dials
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Network
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

namespace Network

variable {u : Dials} {I : Type} (Q : Network u I)

variable [Fintype I] (v : u.Valid)

theorem pair (c : u.History u.h) {i j : I} (hi : Q.w.place i = Q.w.place j) (hne : i ≠ j) :
    u.gamma*(u.rate u.h)^2 ≤ v.coin.law.prob (fun x => Q.passes v c x i ∧ Q.passes v c x j) := by
  let g := Q.done v c
  have card : ({i,j} : Finset I).card = 2 := by simp [hne]
  have hh := (g.stage.checked v).passage (s := {i,j}) (card.le.trans v.keys) (by
    intro k hk; left; intro l hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk hl
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [hi]) (v.reliable _ le_rfl)
  change u.gamma*g.raw.rate^({i,j} : Finset I).card ≤ _ at hh
  rw [g.stage.rate,card] at hh
  exact hh.trans (v.coin.law.mono fun _ h => ⟨h (by simp),h (by simp)⟩)

end Network
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Agreement
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

variable {u : Dials} {X Y Z : Type} (Q : Network u X) (Q' : Network u Y) (f : X → Y) (p : ℕ)

variable {Q Q' f p} {R S : ℕ} {i : X}

theorem Agree.less (h : Q.Agree Q' f p R i) {q : ℕ} (hq : q ≤ p) (hs : S ≤ R) : Q.Agree Q' f q S i := by
  induction S generalizing R i with
  | zero => exact True.intro
  | succ s ih =>
    cases R with
    | zero => omega
    | succ r =>
      exact ⟨h.1,h.2.1,fun d hl => ⟨(h.2.2.1 d hl).1,ih (h.2.2.1 d hl).2 (by omega)⟩,
        fun a ha => ⟨(h.2.2.2 a (ha.trans_le hq)).1,ih (h.2.2.2 a (ha.trans_le hq)).2 (by omega)⟩⟩

theorem Agree.cut (h : Q.Agree Q' f p R i) (hs : S ≤ R) : Q.Agree Q' f p S i := h.less le_rfl hs

theorem Agree.symm {e : X ≃ Y} (h : Q.Agree Q' e p R i) : Q'.Agree Q e.symm p R (e i) := by
  induction R generalizing i with
  | zero => exact True.intro
  | succ R ih =>
    simp only [Agree,Equiv.symm_apply_apply]
    refine ⟨h.1.symm,h.2.1.symm,?_,?_⟩
    · intro d hl
      obtain ⟨he,hh⟩ := h.2.2.1 d (h.2.1.mpr hl)
      rw [← he]; exact ⟨e.symm_apply_apply _,ih hh⟩
    · intro a ha
      obtain ⟨he,hh⟩ := h.2.2.2 a ha
      rw [← he]; exact ⟨e.symm_apply_apply _,ih hh⟩

theorem Agree.place (h : Q.Agree Q' f p (R+1) i) : Q.w.place i = Q'.w.place (f i) := congrArg (· / 3) h.1

theorem Agree.shore (h : Q.Agree Q' f p (R+1) i) (d : Bool) : Q.w.Shore d i ↔ Q'.w.Shore d (f i) := by
  simp only [Shore,h.1]

theorem Agree.num (h : Q.Agree Q' f p (R+1) i) (d : Bool) : Q.w.num d i = Q'.w.num d (f i) := by
  simp only [Board.num,loc,h.1]

theorem Fits.refine {r : Q.w.Round} (h : Q.Fits p r) {a : u.Ticket} (ha : u.phase a < p) (P : X → Prop) :
    Q.Fits p (Q.refine r a P) := by
  rintro i d j (hh | ⟨he,hj,_⟩)
  · exact h _ _ _ hh
  · exact ⟨a,ha,he,hj⟩

namespace Matches

variable {e : X ≃ Y} {r : Q.w.Round} {r' : Q'.w.Round} (m : Q.Matches Q' e p R r r')

theorem first : Q.Matches Q' e p 1 Q.first Q'.first :=
  ⟨fun _ _ _ h => h.elim,fun _ _ _ h => h.elim,fun _ h _ => by simp [Network.first,Middle,h.1,h.2.1],by simp [Network.first]⟩

include m

theorem symm : Q'.Matches Q e.symm p R r' r := by
  refine ⟨m.fits',m.fits,?_,?_⟩
  · intro i h d; simpa using (m.mark _ h.symm d).symm
  · intro i h d j; simpa using (m.jump _ h.symm d (e.symm j)).symm

theorem up (h : R ≤ S) : Q.Matches Q' e p S r r' :=
  ⟨m.fits,m.fits',fun i hi => m.mark i (hi.cut h),fun i hi => m.jump i (hi.cut h)⟩

theorem refine {a : u.Ticket} (ha : u.phase a < p) {P : X → Prop} {P' : Y → Prop}
    (hP : ∀ i, Q.Agree Q' e p S i → (P i ↔ P' (e i))) (hle : R ≤ S+2) :
    Q.Matches Q' e p (S+2) (Q.refine r a P) (Q'.refine r' a P') := by
  refine ⟨m.fits.refine ha P,m.fits'.refine ha P',?_,?_⟩
  · intro i h d
    have hm := m.mark _ (h.cut hle) d
    by_cases hc : r.mark i d
    swap
    · simp [Network.refine,hc,mt hm.mpr hc]
    have hs := h.2.2.2 a ha
    simp only [Network.refine,hc,hm.mp hc,true_and]
    split
    · obtain ⟨he,hh⟩ := h.2.2.1 d (r.middle _ _ hc).2
      rw [← he]; exact hP _ (hh.cut (Nat.le_succ _))
    · rw [← hs.1,← hs.2.2.1]
      by_cases hl : Q.w.live (Q.slot a i)
      · obtain ⟨he,hh⟩ := hs.2.2.2.1 (u.side a) hl
        rw [← he,hP _ hh]
      · simp [hl]
  · intro i h d j
    simp only [Network.refine,← (h.2.2.2 a ha).1,e.injective.eq_iff,ne_eq,m.jump _ (h.cut hle)]

theorem step {d : Bool} {j : X} (hm : r.Move i d j) (h : Q.Agree Q' e p (S+1) i) (hR : R ≤ S+1) :
    r'.Move (e i) d (e j) ∧ Q.Agree Q' e p S j := by
  rcases hm with ⟨hl,rfl | hj⟩
  · exact ⟨⟨h.2.1.mp hl,.inl (h.2.2.1 d hl).1⟩,(h.2.2.1 d hl).2⟩
  obtain ⟨a,ha,_,he⟩ := m.fits _ _ _ hj
  exact ⟨⟨h.2.1.mp hl,.inr ((m.jump _ (h.cut hR) _ _).mp hj)⟩,he ▸ (h.2.2.2 a ha).2⟩

end Matches
end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_LocalTests
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

theorem total_le (u : Dials) {b : Budget} {k : ℕ} (h : b ≤ flat k) : total u b ≤ size u*k := by
  apply le_trans (Finset.sum_le_sum fun j _ => h j)
  simp [flat]

theorem total_spend {u : Dials} {b c : Budget} {j : ℕ} (hj : j < size u) (h : atLayer j + b ≤ c) :
    total u b + 1 ≤ total u c := by
  have hh := Finset.sum_le_sum (s := Finset.range (size u)) (fun i _ => h i)
  simp only [Pi.add_apply,Finset.sum_add_distrib,atLayer,Finset.sum_ite_eq',Finset.mem_range,hj,↓reduceIte] at hh
  exact (Nat.add_comm ..).le.trans hh

variable {u : Dials} {X Y : Type} {Q : Network u X} {Q' : Network u Y} {e : X ≃ Y}
  {p R S : ℕ} {r : Q.w.Round} {r' : Q'.w.Round} {i j : X} {area : Set ℕ} {d : Bool}
  {b : Budget} {l : List X}

namespace Matches

variable (m : Q.Matches Q' e p R r r')
include m

theorem trip (ht : r.Trip area i j b l) (hR : R ≤ S) (h : Q.Agree Q' e p (S+total u b) i) :
    r'.Trip area (e i) (e j) b (l.map e) ∧ Q.Agree Q' e p S j ∧ ∀ g ∈ l, Q.Agree Q' e p S g := by
  induction ht with
  | nil => exact ⟨.nil,h.cut (by omega),by simp⟩
  | @go i j k d b a path hi hm ha ht ih =>
    have cost := total_spend (u := u) (Q.w.bound i) ha
    have hh := h.cut (show S+total u a+1 ≤ S+total u b by omega)
    obtain ⟨hm',hj⟩ := m.step hm hh (by omega)
    obtain ⟨ht,hk,hg⟩ := ih hj
    have mark := m.mark _ (h.cut (by omega)) d
    have key := hh.2.2.1 d hm.1
    have charge : (r.charge i d).map e = r'.charge (e i) d := by
      simp only [Round.charge,mark]; split <;> simp [key.1]
    rw [List.map_append,charge]
    refine ⟨.go (hh.place ▸ hi) hm' (hh.1 ▸ ha) ht,hk,fun g h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · rw [(r.charge_mem.mp h).2]; exact key.2.cut (by omega)
    · exact hg _ h

theorem test (ht : l ∈ r.test area d b i) (hR : R ≤ S+1) (h : Q.Agree Q' e p (S+1+total u b) i) :
    l.map e ∈ r'.test area d b (e i) ∧ ∀ g ∈ l, Q.Agree Q' e p (S+1) g := by
  obtain ⟨j,he,ht⟩ := ht
  obtain ⟨ht,hj,hg⟩ := m.trip ht hR h
  exact ⟨⟨e j,by simpa only [Round.Ends,hj.place,hj.2.1,hj.shore] using he,ht⟩,hg⟩

theorem covers {s : Finset X} {t : Finset Y} (hR : R ≤ S+1)
    (h : Q.Agree Q' e p (S+1+total u b) i)
    (hp : ∀ g, Q.Agree Q' e p (S+1) g → (g ∈ s ↔ e g ∈ t)) :
    (r.test area d b i).Covers s ↔ (r'.test area d b (e i)).Covers t := by
  constructor
  · intro hc l hl
    obtain ⟨hl',hh⟩ := m.symm.test hl hR h.symm
    rw [e.symm_apply_apply] at hl'
    obtain ⟨g,hg,hs⟩ := hc _ hl'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    have h' := (hp _ (hh j hj).symm).mp hs
    exact ⟨j,hj,by simpa using h'⟩
  · intro hc l hl
    obtain ⟨hl',hh⟩ := m.test hl hR h
    obtain ⟨g,hg,hs⟩ := hc _ hl'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    exact ⟨j,hj,(hp _ (hh j hj)).mpr hs⟩

theorem minimal {s : Finset X} (hR : R ≤ S+1) (h : Q.Agree Q' e p (S+1+total u b) i)
    (hm : (r.test area d b i).Minimal s) : (r'.test area d b (e i)).Minimal (s.map e.toEmbedding) := by
  intro t ht hc
  let a := t.map e.symm.toEmbedding
  have sub : a ⊂ s := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun j hj => ?_,?_⟩
    · have : e j ∈ t := by simpa [a] using hj
      simpa using ht.subset this
    · intro he
      have := Finset.card_lt_card ht
      have := congrArg Finset.card he
      simp only [a,Finset.card_map] at *; omega
  exact hm a sub ((m.covers hR h (fun _ _ => by simp [a])).mpr hc)

theorem support {s : Finset X} (hR : R ≤ S+1) (h : Q.Agree Q' e p (S+1+total u b) i)
    (hc : (r.test area d b i).Covers s) (hm : (r.test area d b i).Minimal s) :
    ∀ g ∈ s, Q.Agree Q' e p (S+1) g := by
  intro g hg
  obtain ⟨l,t,hh,_⟩ := hm.essential hc hg
  exact (m.test hh hR h).2 _ (by simp)

theorem on (ho : r.On area d i j) (h : Q.Agree Q' e p (R+1+size u) i) : r'.On area d (e i) (e j) := by
  obtain ⟨v,hr,hv,hm,rfl⟩ := ho
  have ray : ∀ i, Q.w.Ray area d i v → Q.Agree Q' e p (R+1+(Q.w.loc d v-Q.w.loc d i)) i →
      Q'.w.Ray area d (e i) (e v) ∧ Q.Agree Q' e p (R+1) v := by
    clear hr hv hm
    intro i ht
    induction ht with
    | self => exact fun h => ⟨.self,h.cut (by omega)⟩
    | @go i j hi hl ht ih =>
      intro h
      have := ht.forward
      have := Q.w.loc_step d hl
      have hh := h.cut (show R+1+(Q.w.loc d j-Q.w.loc d (Q.w.step i d))+1 ≤ _ by omega)
      obtain ⟨he,hj⟩ := hh.2.2.1 d hl
      obtain ⟨ht,hv⟩ := ih hj
      exact ⟨.go (hh.place ▸ hi) (hh.2.1.mp hl) (he ▸ ht),hv⟩
  have small : Q.w.loc d v ≤ size u := by
    have := Q.w.bound v
    unfold size loc; split <;> omega
  obtain ⟨ht,hh⟩ := ray _ hr (h.cut (by omega))
  exact ⟨e v,ht,hh.place ▸ hv,(m.mark _ (hh.cut (by omega)) _).mp hm,(hh.2.2.1 _ (r.middle _ _ hm).2).1.symm⟩

end Matches
end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Relabel
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Dials

variable {I : Type} (u : Dials) (e : Equiv.Perm I)

theorem tables_apply (x : Table (u.Cell I)) (b : u.Cell I) : u.tables e x (u.cells e b) = x b := by
  simp [tables,Equiv.arrowCongr_apply]

theorem tables_id (x : Table (u.Cell I)) : u.tables (Equiv.refl I) x = x := by
  have h : u.cells (Equiv.refl I) = Equiv.refl _ := by
    apply Equiv.ext
    rintro ⟨k,i | ⟨j,s⟩⟩ <;> simp [cells]
  ext; simp [tables,h]

theorem bias_cells (b : u.Cell I) : u.bias (u.cells e b) = u.bias b := by
  rcases b with ⟨k,i | ⟨j,s⟩⟩
  · rfl
  · change Real.exp (_ * _ ^ (s.map e.toEmbedding).card) = _
    rw [Finset.card_map]; rfl

variable [Fintype I] {u} (v : u.Valid)

theorem Valid.invariant (E : Table (u.Cell I) → Prop) :
    v.coin.law.prob (fun x => E (u.tables e x)) = v.coin.law.prob E := by
  apply Law.preserve
  intro x
  change (∏ b, (v.coin.bit b).mass (u.tables e x b)) = ∏ b, (v.coin.bit b).mass (x b)
  rw [← Equiv.prod_comp (u.cells e)]
  simp only [tables_apply,Coins.bit,Valid.coin,bias_cells]

theorem Valid.atom_same (k : Fin (u.h+1)) (i : I) (x : Table (u.Cell I)) :
    i ∈ (v.atom k).pins.success x ↔ e i ∈ (v.atom k).pins.success (u.tables e x) := by
  simp only [Coins.Raw.mem,Valid.atom,Coins.All,Finset.mem_singleton,forall_eq]
  exact iff_of_eq (congrArg (· = true) (u.tables_apply e x (k,.inl i)).symm)

end OAI.Geometry.Hirsch.Layer.Dials

namespace OAI.Geometry.Hirsch.Layer.Pins

variable {I Ω : Type} [Fintype Ω] {p : Law Ω} {pins pins' : Pins p I}
  {e : Equiv.Perm I} {f : Equiv.Perm Ω}

namespace Equivariant

variable (h : pins.Equivariant pins' e f)
include h

theorem weight (s : Finset I) : pins.weight s = pins'.weight (e.finsetCongr s) := by
  simp [Pins.weight,h.rate]

theorem mass (B : Finset (Finset I)) : pins.mass B = pins'.mass (e.finsetCongr.finsetCongr B) := by
  simp only [Pins.mass,Equiv.finsetCongr_apply,Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => h.weight s

theorem subset (s : Finset I) (x : Ω) :
    s ⊆ pins.success x ↔ e.finsetCongr s ⊆ pins'.success (f x) := by
  constructor
  · intro h' j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact (h.success _ _).mp (h' hi)
  · exact fun hh i hi => (h.success _ _).mpr (hh (by simpa using hi))

theorem given {E E' : Ω → Prop} (he : ∀ x, E x ↔ E' (f x)) (s : Finset I) :
    pins.given E s = pins'.given E' (e.finsetCongr s) := by
  unfold Pins.given Pins.joint
  rw [h.weight,← h.law (fun x => E' x ∧ e.finsetCongr s ⊆ pins'.success x)]
  exact congrArg (· / _) (p.eq_prob fun x => and_congr (he x) (h.subset s x))

theorem screen {K : ℕ} (t : Thresholds K) {E E' : Ω → Prop} (he : ∀ x, E x ↔ E' (f x)) (x : Ω) :
    pins.Screen t E x ↔ pins'.Screen t E' (f x) := by
  unfold Screen Compatible
  rw [he x]
  apply and_congr_right
  intro _
  constructor
  · intro hh s hs hk
    obtain ⟨s,rfl⟩ := e.finsetCongr.surjective s
    have card : (e.finsetCongr s).card = s.card := Finset.card_map _
    rw [card,← h.given he]
    exact hh _ ((h.subset _ x).mpr hs) (card ▸ hk)
  · intro hh s hs hk
    have card : (e.finsetCongr s).card = s.card := Finset.card_map _
    rw [h.given he s,← card]
    exact hh _ ((h.subset _ x).mp hs) (card.symm ▸ hk)

end Equivariant
end OAI.Geometry.Hirsch.Layer.Pins
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_LocalBooks
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

variable {u : Dials} {I Ω : Type} [Fintype I] [Fintype Ω] {Q Q' : Network u I} {e : Equiv.Perm I}
  {p R S : ℕ} {r : Q.w.Round} {r' : Q'.w.Round} {i : I} {area : Set ℕ} {d : Bool}
  {law : Law Ω} {pins pins' : Pins law I} {K : ℕ} {gamma alpha : ℝ}
  {g : Trial.Gates pins Q.w.place K gamma alpha} {g' : Trial.Gates pins' Q'.w.place K gamma alpha}
  {f : Equiv.Perm Ω}

omit [Fintype I] [Fintype Ω] in
theorem Related.symm {a a' : Ω → Finset I} (h : Q.Related Q' e p R f a a') :
    Q'.Related Q e.symm p R f.symm a' a := fun i hi x => by simpa using (h _ hi.symm (f.symm x)).symm

omit [Fintype I] [Fintype Ω] in
theorem Related.up {a a' : Ω → Finset I} (h : Q.Related Q' e p R f a a') (hle : R ≤ S) :
    Q.Related Q' e p S f a a' := fun i hi => h i (hi.cut hle)

omit [Fintype I] in
theorem left_eq {s : Finset I} (h : ∀ g ∈ s, Q.Agree Q' e p (R+1) g) :
    Q.w.left d s = Q'.w.left d (e.finsetCongr s) := by
  unfold left
  congr 1
  ext z
  constructor
  · rintro ⟨i,hi,hs,he⟩
    exact ⟨e i,by simpa using hi,((h _ hi).shore _).mp hs,((h _ hi).num _).symm.trans he⟩
  · rintro ⟨j,hj,hs,he⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i,hi,((h _ hi).shore _).mpr hs,((h _ hi).num _).trans he⟩

namespace Matches

variable (m : Q.Matches Q' e p R r r') (hp : Q.Related Q' e p R f g.pass g'.pass)
  {a b : Budget} {s : Finset I}

include m hp in
theorem cut_map (hab : a ≤ b) (h : Q.Agree Q' e p (R+1+total u b) i)
    (hs : s ∈ g.cuts (r.test area d a i) (r.test area d b i)) :
    e.finsetCongr s ∈ g'.cuts (r'.test area d a (e i)) (r'.test area d b (e i)) ∧
      ∀ j ∈ s, Q.Agree Q' e p (R+1) j := by
  obtain ⟨hk,hc,hm,x,hx⟩ := g.mem_cuts.mp hs
  have cost : total u a ≤ total u b := Finset.sum_le_sum fun x _ => hab x
  have h' := h.cut (show R+1+total u a ≤ _ by omega)
  have hs := m.support (Nat.le_succ _) h' (Round.test_mono _ _ _ _ hab _ hc) hm
  refine ⟨g'.mem_cuts.mpr ⟨by simpa using hk,?_,m.minimal (Nat.le_succ _) h' hm,f x,?_⟩,hs⟩
  · exact (m.covers (Nat.le_succ _) h (fun _ _ => by simp)).mp hc
  intro j hj
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
  exact (hp _ ((hs _ hk).cut (Nat.le_succ _)) x).mp (hx hk)

include m hp in
theorem cuts (hab : a ≤ b) (h : Q.Agree Q' e p (R+1+total u b) i) :
    e.finsetCongr.finsetCongr (g.cuts (r.test area d a i) (r.test area d b i)) =
      g'.cuts (r'.test area d a (e i)) (r'.test area d b (e i)) := by
  ext t
  constructor
  · intro hh
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hh
    exact (m.cut_map hp hab h hs).1
  · intro ht
    have hs := (m.symm.cut_map hp.symm hab h.symm ht).1
    rw [e.symm_apply_apply,← Equiv.finsetCongr_symm] at hs
    exact Finset.mem_map.mpr ⟨_,hs,e.finsetCongr.apply_symm_apply t⟩

variable {D : Depths K} {M A : ℝ} {old : Q.w.Round} {old' : Q'.w.Round}
  (L : Ledger g old area d D M A) (L' : Ledger g' old' area d D M A)

theorem bound (u : Dials) {b : Budget} (hb : b ≤ flat D.max) : 1+total u b ≤ span u D :=
  Nat.add_le_add_left (total_le _ hb) 1

include m hp in
theorem band (h : Q.Agree Q' e p (R+span u D) i) :
    e.finsetCongr.finsetCongr (L.band r i) = L'.band r' (e i) := by
  have hD := D.order
  have hi := h.cut (show R+1 ≤ R+span u D by unfold span; omega)
  have he : L.depth i = L'.depth (e i) := by unfold Ledger.depth ahead; rw [hi.1]
  have hl : flat D.near ≤ L.depth i :=
    (show flat D.near ≤ flat D.band from fun _ => show D.near ≤ D.band by omega).trans (L.range_depth i).1
  have hh := bound u ((L.range_depth i).2.trans (show flat (D.band+1) ≤ flat D.max from fun _ => hD.2.2.2.2))
  unfold Ledger.band Ledger.book
  rw [← he]
  exact m.cuts hp hl (h.cut (by omega))

include hp in
theorem close_map (m : Q.Matches Q' e p R old old') (h : Q.Agree Q' e p (R+span u D) i)
    {z : ℕ} (hs : s ∈ L.close i z) : e.finsetCongr s ∈ L'.close (e i) z := by
  obtain ⟨hs,j,hj,ho,hl,hh⟩ := Finset.mem_filter.mp hs
  have hD := D.order
  have hb : flat (4*D.near) ≤ flat D.max := fun _ => show 4*D.near ≤ D.max by omega
  have h₁ := bound u hb
  have h₂ := Nat.le_mul_of_pos_right (size u) (by omega : 0 < D.max)
  have h' := h.cut (show R+1+size u ≤ R+span u D by unfold span; omega)
  have le : flat D.near ≤ flat (4*D.near) := fun _ => show D.near ≤ 4*D.near by omega
  obtain ⟨hs,hs'⟩ := m.cut_map hp le (h.cut (by omega)) hs
  have eq := (hs' _ hj).num d
  have eq' := (h'.cut (show R+1 ≤ _ by omega)).num d
  have he := left_eq (d := d) hs'
  exact Finset.mem_filter.mpr ⟨hs,e j,by simpa using hj,m.on ho h',by omega,by omega⟩

include hp in
theorem close (m : Q.Matches Q' e p R old old') (h : Q.Agree Q' e p (R+span u D) i) (z : ℕ) :
    e.finsetCongr.finsetCongr (L.close i z) = L'.close (e i) z := by
  ext t
  constructor
  · intro hh
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hh
    exact close_map hp L L' m h hs
  · intro ht
    have hs := close_map hp.symm L' L m.symm h.symm ht
    rw [e.symm_apply_apply,← Equiv.finsetCongr_symm] at hs
    exact Finset.mem_map.mpr ⟨_,hs,e.finsetCongr.apply_symm_apply t⟩

end Matches
end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Tracks
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

variable {u : Dials} {I : Type} [Fintype I] {Q Q' : Network u I} {e : Equiv.Perm I}
  {p R k : ℕ} {v : u.Valid} {c : u.History k}

theorem radius_mono (u : Dials) : Monotone (radius u) := by
  apply monotone_nat_of_le_succ
  intro k; rw [radius]; omega

namespace Tracks

variable {g : Q.Process v k c} {g' : Q'.Process v k c} (h : Tracks e p g g') {i : I}

include h in
theorem checked : Q.Related Q' e p (checkRadius u k) (u.tables e) g.checked.pass g'.checked.pass := by
  intro i hi x
  have hD := (u.D k).order
  have cost := Matches.bound u (D := u.D k) (show flat (u.D k).step ≤ flat (u.D k).max from
    fun _ => show (u.D k).step ≤ (u.D k).max by have := (u.D k).order; unfold Depths.near at *; omega)
  have hh := hi.cut (show radius u k + 1 + total u (flat (u.D k).step) ≤ checkRadius u k by
    unfold checkRadius reach; omega)
  have eq := (hh.cut (show radius u k + 1 ≤ _ by omega)).place
  let d := u.east k c
  have bad : ∀ x, Stage.bad u k g.rule g.round d i x ↔ Stage.bad u k g'.rule g'.round d (e i) (u.tables e x) := by
    intro x
    simp only [Stage.bad,Stamp.bad,Round.Cover,home,← eq]
    apply h.round.covers (Nat.le_succ _) hh
    intro j hj
    simp only [Coins.Rules.watch,Coins.Raw.force_empty,Finset.mem_sdiff,Stamp.hidden,
      Finset.mem_filter,Finset.mem_univ,true_and,hj.place,eq,h.pass _ (hj.cut (Nat.le_succ _)) x]
  have base := h.pass i (hh.cut (by omega)) x
  have hs := h.pins.screen u.tests bad x
  simp only [Process.checked,Stage.screened,Coins.Rules.mem,Coins.Rules.screen,← and_assoc] at *
  exact and_congr base hs

variable (hk : k < u.h) (s : u.Scale) (b : u.Bin)

include h in
theorem scale (hi : Q.Agree Q' e p (checkRadius u k + reach u k) i) :
    g.stage.scale v hk i = g'.stage.scale v hk (e i) := by
  have eq := (hi.cut (show 1 ≤ _ by unfold reach Matches.span; omega)).place
  let j := Q.w.place i / u.a^(k+1)
  let L := g.stage.ledger v hk j
  let L' := g'.stage.ledger v hk j
  have hr := h.round.up (show radius u k ≤ checkRadius u k by unfold checkRadius; omega)
  have hh : ∀ z, e.finsetCongr.finsetCongr (L.close i z) = L'.close (e i) z :=
    fun z => Matches.close h.checked L L' hr hi z
  have hs : L.colors u.a u.h u.theta i = L'.colors u.a u.h u.theta (e i) := by
    funext t
    simp only [Ledger.colors,h.pins.mass,hh]
  exact hs.trans (congrArg (fun a => (g'.stage.ledger v hk (a/u.a^(k+1))).colors u.a u.h u.theta (e i)) eq)

include h in
theorem mid (hp : 2*k < p) :
    Q.Matches Q' e p (midRadius u k) (g.mid hk s) (g'.mid hk s) := by
  apply h.round.refine (a := u.ticket hk c s none) hp (S := checkRadius u k + reach u k)
  · intro i hi; rw [h.scale hk hi]
  · unfold checkRadius; omega

include h in
theorem band (hp : 2*k < p) (hi : Q.Agree Q' e p (midRadius u k + reach u k) i) :
    e.finsetCongr.finsetCongr (g.stage.band v hk (g.mid hk s) i) = g'.stage.band v hk (g'.mid hk s) (e i) := by
  have eq := (hi.cut (show 1 ≤ _ by unfold midRadius; omega)).place
  let j := Q.w.place i / u.a^(k+1)
  have h₁ : Q.w.place i ∈ piece (u.a^(k+1)) j := rfl
  have h₂ : Q'.w.place (e i) ∈ piece (u.a^(k+1)) j := eq ▸ h₁
  rw [g.stage.band_eq v hk h₁,g'.stage.band_eq v hk h₂]
  apply (h.mid hk s hp).band (h.checked.up (by unfold midRadius; omega)) _ _ hi

include h in
theorem pick (hp : 2*k < p) (hi : Q.Agree Q' e p (midRadius u k + reach u k) i) :
    g.stage.pick v hk (g.mid hk s) i = g'.stage.pick v hk (g'.mid hk s) (e i) := by
  unfold Stage.pick
  rw [h.pins.mass,h.band hk s hp hi]

include h in
theorem last (hp : 2*k+1 < p) :
    Q.Matches Q' e p (radius u (k+1)) (g.last hk s b) (g'.last hk s b) := by
  apply (h.mid hk s (by omega)).refine (a := u.ticket hk c s (some b)) hp (S := midRadius u k + reach u k)
  · intro i hi; rw [h.pick hk s (by omega) hi]
  · omega

include h in
theorem bars (hp : 2*k < p) (hi : Q.Agree Q' e p (midRadius u k + reach u k) i) (x : Table (u.Cell I)) :
    Coins.All (g.stage.bars v hk (v.foil hk g.stage.rate) (g.mid hk s) i) x ↔
    Coins.All (g'.stage.bars v hk (v.foil hk g'.stage.rate) (g'.mid hk s) (e i)) (u.tables e x) := by
  unfold Stage.bars
  rw [h.pick hk s hp hi,← h.band hk s hp hi]
  split
  · simp [Coins.All]
  · rename_i j hj
    simp only [Coins.All,Foil.bits,Finset.forall_mem_image,Equiv.finsetCongr_apply,Finset.forall_mem_map]
    apply forall_congr'; intro a
    apply imp_congr_right; intro _
    exact iff_of_eq (congrArg (· = true) (u.tables_apply e x (⟨k+1,by omega⟩,.inr (j,a))).symm)

include h in
theorem succ (hp : 2*k+1 < p) : Tracks e p (g.succ hk s b) (g'.succ hk s b) := by
  have atom := v.atom_same e (⟨k+1,by omega⟩ : Fin (u.h+1))
  refine ⟨⟨(g.succ hk s b).stage.rate.trans (g'.succ hk s b).stage.rate.symm,v.invariant e,?_⟩,
    h.last hk s b hp,?_⟩
  · intro i x
    simp only [Process.succ,Coins.Raw.join_success,Finset.mem_inter]
    exact and_congr (h.pins.success _ _) (atom _ _)
  intro i hi x
  have hh := hi.cut (show midRadius u k + reach u k ≤ radius u (k+1) by
    unfold midRadius checkRadius; rw [radius]; omega)
  have hg := h.checked i (hh.cut (by unfold midRadius; omega)) x
  have hb := h.bars hk s (by omega) hh x
  simp only [Process.succ,Stage.advance,Stamp.Fresh.advance,Coins.Rules.next_pass]
  exact and_congr hg (and_congr (atom i x) hb)

end Tracks
end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Locality
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

variable {u : Dials} {I : Type} [Fintype I] {Q Q' : Network u I} {e : Equiv.Perm I}
  {p k : ℕ} (v : u.Valid)

theorem tracks (hk : k ≤ u.h) (hp : 2*k ≤ p) (c : u.History k) :
    Tracks e p (Q.process v k hk c) (Q'.process v k hk c) := by
  induction k with
  | zero =>
    refine ⟨⟨rfl,v.invariant e,v.atom_same e 0⟩,Matches.first,?_⟩
    intro i _ x
    simp only [process,Coins.Rules.mem,Coins.Rules.initial,Coins.All,Finset.notMem_empty,IsEmpty.forall_iff,
      implies_true,and_true]
    exact v.atom_same e 0 _ _
  | succ k ih =>
    obtain ⟨⟨c,s⟩,b⟩ := c
    exact (ih (by omega) (by omega) c).succ (by omega) s b (by omega)

theorem local_want (a : u.Ticket) {i : I} (h : Q.Agree Q' e (u.phase a) (window u) i) :
    Q.want v a i ↔ Q'.want v a (e i) := by
  obtain ⟨⟨k,hk⟩,⟨c,s⟩,b⟩ := a
  have hr : radius u (k+1) ≤ window u := radius_mono u (by omega)
  rw [radius] at hr
  cases b with
  | none =>
    have g := tracks (Q := Q) (Q' := Q') (e := e) v hk.le (le_refl (2*k)) c
    have eq := g.scale hk (h.cut (show checkRadius u k+reach u k ≤ window u by unfold checkRadius; omega))
    simp only [want,eq]
  | some b =>
    have g := tracks (Q := Q) (Q' := Q') (e := e) v hk.le (Nat.le_succ (2*k)) c
    have eq := g.pick hk s (by omega) (h.cut (show midRadius u k+reach u k ≤ window u by
      unfold midRadius checkRadius; omega))
    simp only [want,eq]

theorem local_pass (c : u.History u.h) {i : I} (h : Q.Agree Q' e (2*u.h) (window u) i)
    (x : Table (u.Cell I)) : Q.passes v c x i ↔ Q'.passes v c (u.tables e x) (e i) :=
  (tracks v le_rfl le_rfl c).checked _ (h.cut (by unfold window checkRadius; rw [radius]; omega)) x

theorem final_fits (Q : Network u I) (c : u.History u.h) : Q.Fits (2*u.h) (Q.done v c).round :=
  (tracks (Q := Q) (Q' := Q) (e := Equiv.refl I) v le_rfl le_rfl c).round.fits

theorem color (Q : Network u I) (key : Bool → I) (k : ℕ) (hk : k ≤ u.h) :
    ∃ c : u.History k, ∀ a, Enrolled u k c a → Q.want v a (key (u.side a)) := by
  induction k with
  | zero => exact ⟨(),fun _ h => h.elim⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih (by omega)
    have h : k < u.h := by omega
    let g := Q.process v k h.le c
    let i := key (u.east k c)
    let s := g.stage.scale v h i
    let b := g.stage.pick v h (g.mid h s) i
    refine ⟨((c,s),b),?_⟩
    rintro a (ha | ⟨_,rfl | rfl⟩)
    · exact hc _ ha
    · rfl
    · rfl

theorem marks (Q : Network u I) {i : I} {d : Bool} (hi : Q.w.Middle i) (hl : Q.w.live i)
    (k : ℕ) (hk : k ≤ u.h) (c : u.History k)
    (ha : ∀ a, Enrolled u k c a → Q.accepts v a i d) : (Q.process v k hk c).round.mark i d := by
  induction k with
  | zero => exact ⟨hi,hl⟩
  | succ k ih =>
    have h : k < u.h := by omega
    exact ⟨⟨ih h.le c.1.1 (fun a h => ha a (.inl h)),ha _ (.inr ⟨h,.inl rfl⟩)⟩,
      ha _ (.inr ⟨h,.inr rfl⟩)⟩

end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Neighborhood
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

namespace Edges

variable {X L A : Type} [Fintype L] (f : Edges X L)

theorem root (k : ℕ) (i : X) : i ∈ f.ball k i := by cases k <;> simp [ball]

theorem sub (k : ℕ) (i : X) (a : L) : f.ball k (f i a) ⊆ f.ball (k+1) i := by
  intro j hj; exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hj⟩)

theorem grow (i : X) {k m : ℕ} (hm : k ≤ m) : f.ball k i ⊆ f.ball m i := by
  induction k generalizing m i with
  | zero => simpa [ball] using f.root m i
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact f.root _ _
      · obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hj
        exact f.sub _ _ a (ih _ (by omega) ha)

theorem card (k : ℕ) (i : X) : (f.ball k i).card ≤ bound L k := by
  induction k generalizing i with
  | zero => simp [ball,bound]
  | succ k ih =>
    unfold ball
    apply (Finset.card_insert_le ..).trans
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => ih (f i a))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    have hh := Finset.card_biUnion_le.trans h
    have pos : 0 < bound L k := by unfold bound; positivity
    rw [show bound L (k+1) = Fintype.card L*bound L k + bound L k by simp [bound,pow_succ',add_mul]]
    exact Nat.add_le_add hh pos

theorem decreasing (rank : X → ℕ) (hr : ∀ i a, rank (f i a) ≤ rank i) (k : ℕ) (i : X) :
    ∀ j ∈ f.ball k i, rank j ≤ rank i := by
  induction k generalizing i with
  | zero => simp [ball]
  | succ k ih =>
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rfl
    · obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hj
      exact (ih _ _ ha).trans (hr _ a)

omit [Fintype L] in
theorem trunc (a : X → A) {k m : ℕ} (h : k ≤ m) {i j : X} (he : f.view a m i = f.view a m j) :
    f.view a k i = f.view a k j := by
  induction m,h using Nat.le_induction with
  | base => exact he
  | succ m _ ih => exact ih (congrArg Prod.fst he)

omit [Fintype L] in
theorem targets (a : X → A) {k : ℕ} {i j : X} (he : f.view a (k+1) i = f.view a (k+1) j) (l : L) :
    f.view a k (f i l) = f.view a k (f j l) := congrFun (congrArg Prod.snd he) l

theorem score_falls (a : X → A) (S : Finset A) {m : ℕ} (hs : S.card ≤ m) {i : X} {l : L}
    (hi : a i ∈ S) (hn : a i ∉ f.tally a m (f i l)) :
    f.score a S m (f i l) < f.score a S m i := by
  let c := fun i k => ((f.tally a k i) ∩ S).card
  have step : ∀ k ∈ Finset.range m, c (f i l) k + 1 ≤ c i (k+1) := by
    intro k hk
    have sub := Finset.image_mono a (f.sub k i l)
    have notin : a i ∉ f.tally a k (f i l) :=
      fun h => hn (Finset.image_mono a (f.grow _ (Finset.mem_range.mp hk).le) h)
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_inter sub Finset.Subset.rfl,fun he => ?_⟩
    have hh : a i ∈ f.tally a (k+1) i ∩ S :=
      Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (f.root _ _),hi⟩
    exact notin (Finset.mem_inter.mp (he.symm ▸ hh)).1
  have hh := Finset.sum_le_sum step
  have pos : 0 < c i 0 := Finset.card_pos.mpr
    ⟨a i,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (f.root _ _),hi⟩⟩
  have last : c (f i l) m ≤ m := (Finset.card_le_card Finset.inter_subset_right).trans hs
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,mul_one] at hh
  change (∑ k ∈ Finset.range (m+1), c (f i l) k) < ∑ k ∈ Finset.range (m+1), c i k
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  omega

end Edges
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Realization
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.Board.Naming.instFintypeNodeName
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Network

variable {X I : Type} {u : Dials} (Q : Network u X) (p : ℕ)

variable {Q p} {i : X} {R : ℕ}

theorem basic_sub (hl : Q.w.live i) (d : Bool) : Q.ball p R (Q.w.step i d) ⊆ Q.ball p (R+1) i := by
  simpa [ball,edges,hl] using (Q.edges p).sub R i (.inl d)

theorem slot_sub {a : u.Ticket} (ha : u.phase a < p) : Q.ball p R (Q.slot a i) ⊆ Q.ball p (R+1) i := by
  simpa [ball,edges,ha] using (Q.edges p).sub R i (.inr a)

theorem Agree.compare {Q₁ Q₂ : Network u I} {f g : X → I} {e : Equiv.Perm I}
    (h₁ : Q.Agree Q₁ f p R i) (h₂ : Q.Agree Q₂ g p R i)
    (he : ∀ j ∈ Q.ball p R i, e (f j) = g j) : Q₁.Agree Q₂ e p R (f i) := by
  induction R generalizing i with
  | zero => exact True.intro
  | succ R ih =>
    have eq := he i ((Q.edges p).root _ i)
    simp only [Agree,eq]
    refine ⟨h₁.1.symm.trans h₂.1,h₁.2.1.symm.trans h₂.2.1,?_,?_⟩
    · intro d hl
      have hl' := h₁.2.1.mpr hl
      obtain ⟨e₁,a₁⟩ := h₁.2.2.1 d hl'
      obtain ⟨e₂,a₂⟩ := h₂.2.2.1 d hl'
      rw [← e₁,← e₂]
      have hh := fun j hj => he j (basic_sub hl' d hj)
      exact ⟨hh _ ((Q.edges p).root _ _),ih a₁ a₂ hh⟩
    · intro a ha
      obtain ⟨e₁,a₁⟩ := h₁.2.2.2 a ha
      obtain ⟨e₂,a₂⟩ := h₂.2.2.2 a ha
      rw [← e₁,← e₂]
      have hh := fun j hj => he j (slot_sub ha hj)
      exact ⟨hh _ ((Q.edges p).root _ _),ih a₁ a₂ hh⟩

theorem permute (A : Finset X) (f g : X → I)
    (he : ∀ i ∈ A, ∀ j ∈ A, f i = f j ↔ g i = g j) :
    ∃ e : Equiv.Perm I, ∀ i ∈ A, e (f i) = g i := by
  let S := A.image f
  have ex : ∀ y : ↥S, ∃ i ∈ A, f i = y.val := fun y => Finset.mem_image.mp y.property
  choose rep hr hf using ex
  have inj : Function.Injective (fun y => g (rep y)) := fun x y h =>
    Subtype.ext ((hf x).symm.trans (((he _ (hr x) _ (hr y)).mpr h).trans (hf y)))
  obtain ⟨e,hh⟩ := Equiv.Perm.exists_extending_pair (fun y : ↥S => y.val) _ Subtype.val_injective inj
  refine ⟨e,fun i hi => ?_⟩
  let y : ↥S := ⟨f i,Finset.mem_image_of_mem _ hi⟩
  exact (hh y).trans ((he _ (hr y) _ hi).mp (hf y))

theorem Consistent.realize {A : Finset X} {f : X → I} {rank : X → ℕ} (h : Q.Consistent p A f rank)
    (x : X) : ∃ N : Network u I, ∀ R i, Q.ball p R i ⊆ A → Q.Agree N f p R i := by
  let B := A.image f
  have choose : ∀ b, ∃ i, (b ∈ B → i ∈ A) ∧ (b ∈ Set.range f → f i = b) := by
    intro b
    by_cases hb : b ∈ B
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hb
      exact ⟨i,fun _ => hi,fun _ => he⟩
    by_cases hh : b ∈ Set.range f
    · exact ⟨hh.choose,fun h => (hb h).elim,fun _ => hh.choose_spec⟩
    · exact ⟨x,fun h => (hb h).elim,fun h => (hh h).elim⟩
  choose rep mem eq using choose
  have key : ∀ i, f (rep (f i)) = f i := fun i => eq _ ⟨i,rfl⟩
  have layer := fun i => h.layer _ _ (key i)
  have ht := fun i => h.height _ _ (key i)
  let board : Board I (u.a^u.h) := {
    layer := fun b => Q.w.layer (rep b)
    bound := fun b => Q.w.bound _
    live := fun b => b ∈ B ∧ Q.w.live (rep b)
    step := fun b d => f (Q.w.step (rep b) d)
    west := fun b hb => by rw [layer]; exact Q.w.west _ hb.2
    east := fun b hb => by rw [layer]; exact Q.w.east _ hb.2
    rank := fun b => rank (rep b)
    decrease := by
      intro b hb d; rw [ht]
      have hh := h.falls _ (mem _ hb.1) (.inl d)
      simp only [edges,ite_eq_left hb.2] at hh
      exact hh (fun he => (Q.w.decrease _ hb.2 d).ne (congrArg Q.w.rank he)) }
  let N : Network u I := {
    w := board
    slot := fun a b => if b ∈ B ∧ u.phase a < p then f (Q.slot a (rep b)) else b
    same := fun a b => by split <;> simp [board,layer,Q.same]
    jump := by
      intro a b hn
      split at hn
      · rename_i hh
        have ne : Q.slot a (rep b) ≠ rep b := by
          intro he; apply hn; rw [he,eq b (by obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh.1; exact ⟨i,hi⟩)]
        have hd := h.falls _ (mem _ hh.1) (.inr a)
        simp only [edges,ite_eq_left hh.2] at hd
        simp only [ite_eq_left hh,board,ht]
        exact ⟨⟨hh.1,(Q.jump _ _ ne).1⟩,hd ne⟩
      · contradiction }
  refine ⟨N,fun R => ?_⟩
  induction R with
  | zero => exact fun _ _ => True.intro
  | succ R ih =>
    intro i hi
    have hm := hi ((Q.edges p).root _ i)
    have hb : f i ∈ B := Finset.mem_image_of_mem _ hm
    have live := h.live _ _ (key i)
    have next := h.next i hm _ (mem _ hb) (key i).symm
    refine ⟨(layer i).symm,by simp [N,board,hb,live],?_,?_⟩
    · intro d hl
      exact ⟨by simpa [N,board,edges,hl,live.mpr hl] using next (.inl d),ih _ ((basic_sub hl d).trans hi)⟩
    · intro a ha
      exact ⟨by simpa [N,edges,hb,ha] using next (.inr a),ih _ ((slot_sub ha).trans hi)⟩

end OAI.Geometry.Hirsch.Layer.Board.Network
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Names
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

namespace Naming

variable (u : Dials)

theorem length_pos (p : ℕ) : 0 < length u p := pow_pos (Hpos u) _

theorem ancestor {p q r s : ℕ} (hq : q < p) (hp : p ≤ P u)
    (h : block u p r / H u = block u p s / H u) : block u q r = block u q s := by
  have he : length u q = (length u p * H u)*H u^(p-q-1) := by
    unfold length; rw [← pow_succ,← pow_add]; congr 1; omega
  simp only [block,he,← Nat.div_div_eq_div_mul]
  exact congrArg (· / _) h

end Naming

open Naming

namespace Legs

variable {u : Dials} {X : Type} (L : Legs u X)

namespace Decoration

variable {L} (A : L.Decoration)

theorem fall (i : X) (a : Label u) (hn : A.fan i a ≠ i) : L.w.rank (A.fan i a) < L.w.rank i := by
  rcases a with d | ⟨t,r⟩
  · by_cases hl : L.w.live i
    · simpa [fan,hl] using L.w.decrease i hl d
    · simp [fan,hl] at hn
  · exact ((A.active r).jump t i hn).2

theorem decrease (i : X) (a : Label u) : L.w.rank (A.fan i a) ≤ L.w.rank i := by
  by_cases he : A.fan i a = i
  · rw [he]
  · exact (A.fall i a he).le

theorem names (r : Radii u) (i j : X) :
    A.name r i = A.name r j ↔ A.fan.view A.data r.val i = A.fan.view A.data r.val j := by simp [name,NodeName]

theorem unique_break {i j : X} {r s : ℕ} (hr : A.Break r i j) (hs : A.Break s i j) : r = s := by
  rcases lt_trichotomy r s with hh | hh | hh
  · exact (hr.2 (A.fan.trunc A.data hh hs.1)).elim
  · exact hh
  · exact (hs.2 (A.fan.trunc A.data hh hr.1)).elim

theorem model (safe : A.Safe) (r : Radii u) (p : ℕ) (B : Finset X) (hb : B.card ≤ M u)
    (good : ∀ i ∈ B, ∀ j ∈ B, ¬A.Break r i j) (x : X) :
    ∃ Q : Network u (NodeName u), ∀ k i, (A.active r).ball p k i ⊆ B → (A.active r).Agree Q (A.name r) p k i := by
  let _ : DecidableEq (Symbol u) := fun _ _ => propDecidable _
  let S := B.image A.symbol
  have bound : S.card ≤ M u := Finset.card_image_le.trans hb
  have data : ∀ i j, A.name r i = A.name r j → A.data i = A.data j :=
    fun i j h => A.fan.trunc A.data (Nat.zero_le _) ((A.names _ _ _).mp h)
  apply Network.Consistent.realize (rank := A.fan.score A.symbol S (M u)) _ x
  refine ⟨fun i j h => congrArg (fun a : NodeData u => a.1.val) (data i j h),?_,?_,?_,?_⟩
  · intro i j h
    exact decide_eq_decide.mp (congrArg (fun a : NodeData u => a.2.1) (data i j h))
  · intro i j h
    apply Finset.sum_congr rfl
    intro k hk
    have hh := congrArg (fun a : NodeData u => a.2.2 ⟨k,Finset.mem_range.mp hk⟩) (data i j h)
    exact congrArg (fun s => (s ∩ S).card) hh
  · intro i hi j hj h a
    have eq : A.fan.view A.data (r.val+1) i = A.fan.view A.data (r.val+1) j :=
      by_contra fun hn => good i hi j hj ⟨(A.names _ _ _).mp h,hn⟩
    have each : ∀ a, A.name r (A.fan i a) = A.name r (A.fan j a) :=
      fun a => (A.names _ _ _).mpr (A.fan.targets _ eq a)
    rcases a with d | a
    · exact each (.inl d)
    · by_cases ha : u.phase a < p
      · simpa [Network.edges,ha,active,fan] using each (.inr (a,r))
      · simpa [Network.edges,ha] using h
  intro i hi a hn
  have ex : ∃ b, (A.active r).edges p i a = A.fan i b := by
    rcases a with d | a
    · exact ⟨.inl d,rfl⟩
    · by_cases ha : u.phase a < p
      · exact ⟨.inr (a,r),by simp [Network.edges,ha,active,fan]⟩
      · simp [Network.edges,ha] at hn
  obtain ⟨b,he⟩ := ex
  rw [he] at hn ⊢
  apply A.fan.score_falls A.symbol S bound (Finset.mem_image_of_mem _ hi)
  intro hh
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hh
  exact safe i j (A.fan.sub _ _ _ hj) ((A.fan.decreasing _ A.decrease _ _ j hj).trans_lt (A.fall _ _ hn)) he.symm

end Decoration
end Legs
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Decoration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

theorem choose_by_rank {X : Type} {Y : X → Type} (rank : X → ℕ) (init : ∀ i, Y i)
    (prop : (∀ i, Y i) → X → Prop)
    (step : ∀ i (a : ∀ i, Y i), ∃ y : Y i, ∀ b, (∀ j, rank j < rank i → a j = b j) → b i = y → prop b i) :
    ∃ b, ∀ i, prop b i := by
  choose take ht using step
  let F := fun i (a : ∀ j, rank j < rank i → Y j) => take i (fun j => if h : rank j < rank i then a j h else init j)
  let wf : WellFounded (fun j i => rank j < rank i) := (measure rank).wf
  let b := wf.fix F
  refine ⟨b,fun i => ht i (fun j => if rank j < rank i then b j else init j) b (by intros; simp_all) ?_⟩
  exact wf.fix_eq F i

namespace Legs.Decoration

open Naming

variable {u : Dials} {X : Type} {L : Legs u X} (A : L.Decoration) (v : u.Valid)

variable {A} {B : L.Decoration} {k : ℕ} {i : X}

theorem ball_eq {P : X → Prop} (hc : ∀ i, P i → ∀ a, P (A.fan i a))
    (he : ∀ i, P i → ∀ a, A.fan i a = B.fan i a) (n : ℕ) (hi : P i) :
    A.fan.ball n i = B.fan.ball n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [Edges.ball]
    congr 2
    funext a; rw [← he _ hi a]; exact ih (hc _ hi _)

theorem fan_eq (h : (A i).slot = (B i).slot) (a : Label u) : A.fan i a = B.fan i a := by
  rcases a with d | ⟨t,r⟩
  · rfl
  · simp only [fan,h]

namespace Below

variable (h : A.Below B k) (hi : L.w.rank i < k)
include h hi

theorem data : A.data i = B.data i := by
  unfold Decoration.data
  congr 2
  funext n
  have eq := ball_eq (P := fun j => L.w.rank j < k) (fun j hj a => (A.decrease j a).trans_lt hj)
    (fun j hj => fan_eq (congrArg Node.slot (h _ hj))) n.val hi
  unfold Edges.tally
  rw [← eq]
  let _ : DecidableEq (Symbol u) := fun _ _ => propDecidable _
  apply Finset.image_congr
  intro j hj
  exact congrArg Node.symbol (h _ ((A.fan.decreasing _ A.decrease _ _ _ hj).trans_lt hi))

theorem view (n : ℕ) : A.fan.view A.data n i = B.fan.view B.data n i := by
  induction n generalizing i with
  | zero => exact h.data hi
  | succ n ih =>
    simp only [Edges.view,ih hi]
    congr 1
    funext a
    rw [← fan_eq (congrArg Node.slot (h _ hi)) a]
    exact ih ((A.decrease _ _).trans_lt hi)

theorem name (r : Radii u) : A.name r i = B.name r i := congrArg (Sigma.mk r) (h.view hi r.val)

theorem agree (r : Radii u) (Q : Network u (NodeName u)) (p n : ℕ) :
    (A.active r).Agree Q (A.name r) p n i ↔ (B.active r).Agree Q (B.name r) p n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have eq := h.name hi r
    have step : ∀ d, L.w.live i → L.w.rank (L.w.step i d) < k := fun d hl => (L.w.decrease i hl d).trans hi
    have slot : ∀ t, L.w.rank ((A i).slot t r) < k := fun t => (A.decrease i (.inr (t,r))).trans_lt hi
    have basic : ∀ d, L.w.live i →
        (A.name r (L.w.step i d) = Q.w.step (A.name r i) d ∧ (A.active r).Agree Q (A.name r) p n (L.w.step i d) ↔
         B.name r (L.w.step i d) = Q.w.step (B.name r i) d ∧ (B.active r).Agree Q (B.name r) p n (L.w.step i d)) :=
      fun d hl => by rw [h.name (step d hl),eq,ih (step d hl)]
    have jump : ∀ t, (A.name r ((A i).slot t r) = Q.slot t (A.name r i) ∧
        (A.active r).Agree Q (A.name r) p n ((A i).slot t r) ↔
        B.name r ((B i).slot t r) = Q.slot t (B.name r i) ∧ (B.active r).Agree Q (B.name r) p n ((B i).slot t r)) :=
      fun t => by rw [← h _ hi,h.name (slot t),eq,ih (slot t)]
    constructor
    · exact fun hh => ⟨eq ▸ hh.1,eq ▸ hh.2.1,fun d hl => (basic d hl).mp (hh.2.2.1 d hl),
        fun t ht => (jump t).mp (hh.2.2.2 t ht)⟩
    · exact fun hh => ⟨eq.symm ▸ hh.1,eq.symm ▸ hh.2.1,fun d hl => (basic d hl).mpr (hh.2.2.1 d hl),
        fun t ht => (jump t).mpr (hh.2.2.2 t ht)⟩

theorem earn (a : u.Ticket) (bin : ℕ) : A.Earn v a bin i ↔ B.Earn v a bin i := by
  simp only [Earn,h.agree hi,h.name hi]

end Below

variable (A)

theorem promised (h : A.Below B (L.w.rank i)) (sym : Symbol u) (hi : B i = A.plan v i sym) :
    B.Promised v i := by
  intro a r j hj he
  let bin := block u (u.phase a) r
  have low : ∀ j, L.along i (!(u.side a)) j → L.w.rank (L.w.step j (u.side a)) < L.w.rank i := by
    intro j hj
    obtain ⟨_,_,hl,_,_,he⟩ := L.info _ _ _ hj
    exact (L.w.decrease _ hl _).trans_le (he.elim (fun h => by rw [h]) LT.lt.le)
  have ex : ∃ j, A.candidate v i a bin j := ⟨j,hj,(h.earn v (low _ hj) a bin).mpr he⟩
  have eq : (B i).slot a r = ex.choose := by rw [hi]; exact dite_eq_left ex
  obtain ⟨hj,he⟩ := ex.choose_spec
  rw [eq]
  exact ⟨(L.info _ _ _ hj).2.2.1,(h.earn v (low _ hj) a bin).mp he⟩

theorem exists_decoration (L : Legs u X) (v : u.Valid) :
    ∃ A : L.Decoration, A.Safe ∧ A.Fixed ∧ ∀ i, A.Promised v i := by
  let goal := fun (B : L.Decoration) i =>
    (∀ j ∈ B.fan.ball (M u+1) i, L.w.rank j < L.w.rank i → B.symbol i ≠ B.symbol j) ∧
    (∀ a (r s : Radii u), block u (u.phase a) r = block u (u.phase a) s → (B i).slot a r = (B i).slot a s) ∧
    B.Promised v i
  suffices ∃ B, ∀ i, goal B i by
    obtain ⟨B,hB⟩ := this
    exact ⟨B,fun i => (hB i).1,fun i => (hB i).2.1,fun i => (hB i).2.2⟩
  apply choose_by_rank L.w.rank L.empty
  intro i A
  let trial : L.Decoration := Function.update A i (plan A v i 0)
  let used := (trial.fan.ball (M u+1) i).image trial.symbol
  have size : used.card < Fintype.card (Symbol u) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans (trial.fan.card _ _))
  obtain ⟨sym,hs⟩ : ∃ sym, sym ∉ used := by
    by_contra! hh
    exact size.not_ge (Finset.card_le_card (show Finset.univ ⊆ used from fun x _ => hh x))
  refine ⟨plan A v i sym,fun B h hi => ⟨?_,?_,promised A v h sym hi⟩⟩
  · intro j hj hr he
    have lower : ∀ j, L.w.rank j < L.w.rank i → B j = trial j := by
      intro j hh
      have hn : j ≠ i := fun he => hh.ne (congrArg L.w.rank he)
      simp [trial,hn,h _ hh]
    let near := fun j => j = i ∨ L.w.rank j < L.w.rank i
    have closed : ∀ j, near j → ∀ a, near (fan B j a) := by
      rintro j (rfl | hj) a
      · by_cases he : fan B j a = j
        · exact .inl he
        · exact .inr (fall B _ _ he)
      · exact .inr ((decrease B _ _).trans_lt hj)
    have same : ∀ j, near j → ∀ a, fan B j a = trial.fan j a := by
      intro j hj
      apply fan_eq
      rcases hj with rfl | hj
      · simp [hi,trial,plan]
      · rw [lower _ hj]
    rw [ball_eq closed same _ (.inl rfl)] at hj
    apply hs
    have eq : trial.symbol j = sym := by simpa [symbol,hi,plan,lower _ hr] using he.symm
    exact Finset.mem_image.mpr ⟨j,hj,eq⟩
  · intro a r s he; simp [hi,plan,he]

end Legs.Decoration
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Bins
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board

open Naming

namespace Naming

variable (u : Dials) (p : ℕ)

theorem product (hp : p ≤ Naming.P u) : H u ^ p * (length u p * H u) = N u := by
  unfold length N; rw [← pow_succ,← pow_add]; congr 1; omega

theorem parent_lt (hp : p ≤ Naming.P u) (r : Radii u) : block u p r/H u < H u ^ p := by
  unfold block
  rw [Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (Nat.mul_pos (length_pos ..) (Hpos _)),product _ _ hp]
  exact r.isLt

theorem card_block (j : ℕ) :
    (Finset.univ.filter (fun r : Radii u => block u p r = j)).card ≤ length u p := by
  rw [← Finset.card_range (length u p)]
  apply Finset.card_le_card_of_injOn (fun r => r.val % length u p)
  · exact fun r _ => Finset.mem_range.mpr (Nat.mod_lt _ (length_pos ..))
  · intro r hr s hs he
    have eq := (Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp hs).2.symm
    change r.val / length u p = s.val / length u p at eq
    exact Fin.ext ((Nat.mod_add_div ..).symm.trans ((congrArg₂ (· + ·) he (congrArg (length u p * ·) eq)).trans
      (Nat.mod_add_div ..)))

end Naming

namespace Legs.Decoration

variable {u : Dials} {X : Type} {L : Legs u X} (A : L.Decoration) (key : Bool → X) (p : ℕ)

theorem region_bound (r : Radii u) : (A.region key p r).card ≤ M u := by
  have h := ((A.active r).edges p).card (R u) (key false)
  have h' := ((A.active r).edges p).card (R u) (key true)
  unfold region M Network.ball
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add h h').trans_eq (two_mul _).symm)

theorem region_sub (r : Radii u) (d : Bool) : (A.active r).ball p (R u) (key d) ⊆ A.region key p r := by
  cases d
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

variable {A key p} {r s : Radii u}

theorem Fixed.slots (h : A.Fixed) (hp : p ≤ Naming.P u) (he : block u p r/H u = block u p s/H u)
    {a : u.Ticket} (ha : u.phase a < p) (i : X) : (A.active r).slot a i = (A.active s).slot a i :=
  h i a r s (ancestor _ ha hp he)

theorem Fixed.region (h : A.Fixed) (hp : p ≤ Naming.P u) (he : block u p r/H u = block u p s/H u) :
    A.region key p r = A.region key p s := by
  have eq : (A.active r).edges p = (A.active s).edges p := by
    funext i a
    rcases a with d | a
    · rfl
    · by_cases ha : u.phase a < p
      · simp only [Network.edges,ite_eq_left ha,h.slots hp he ha]
      · simp [Network.edges,ha]
  unfold Decoration.region Network.ball; rw [eq]

theorem Fixed.agree (h : A.Fixed) (hp : p ≤ Naming.P u) (he : block u p r/H u = block u p s/H u)
    {I : Type} {Q : Network u I} {f : X → I} {k : ℕ} {i : X}
    (hh : (A.active r).Agree Q f p k i) : (A.active s).Agree Q f p k i := by
  induction k generalizing i with
  | zero => exact True.intro
  | succ k ih =>
    refine ⟨hh.1,hh.2.1,fun d hl => ⟨(hh.2.2.1 d hl).1,ih (hh.2.2.1 d hl).2⟩,?_⟩
    intro a ha
    rw [← h.slots hp he ha]
    exact ⟨(hh.2.2.2 a ha).1,ih (hh.2.2.2 a ha).2⟩

theorem Calm.permute (h : A.Calm key p r) (he : block u p s = block u p r) :
    ∃ e : Equiv.Perm (NodeName u), ∀ i ∈ A.region key p r, e (A.name r i) = A.name s i := by
  apply Network.permute
  intro i hi j hj
  rw [A.names,A.names]
  let eq := fun k => A.fan.view A.data k i = A.fan.view A.data k j
  have aux : ∀ x y : ℕ, x ≤ y → block u p x = block u p r → block u p y = block u p r → (eq x ↔ eq y) := by
    intro x y hxy hx
    induction y,hxy using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ y hle ih =>
      intro hy
      have h₁ : block u p x ≤ block u p y := Nat.div_le_div_right hle
      have h₂ : block u p y ≤ block u p (y+1) := Nat.div_le_div_right (Nat.le_succ y)
      have mid : block u p y = block u p r := by omega
      exact (ih mid).trans ⟨fun hh => by_contra (fun hn => h i hi j hj y mid ⟨hh,hn⟩),
        fun hh => A.fan.trunc _ (Nat.le_succ _) hh⟩
  rcases le_total r.val s.val with hr | hr
  · exact aux _ _ hr rfl he
  · exact (aux _ _ hr he rfl).symm

theorem Good.model (h : A.Good key r) (hs : A.Safe) :
    ∃ Q : Network u (NodeName u), ∀ d, (A.active r).Agree Q (A.name r) (Naming.P u) (R u) (key d) := by
  obtain ⟨Q,hQ⟩ := A.model hs r (Naming.P u) _ (A.region_bound key _ r)
    (fun i hi j hj => h _ le_rfl i hi j hj _ rfl) (key true)
  exact ⟨Q,fun d => hQ _ _ (A.region_sub key _ r d)⟩

theorem Good.earn (h : A.Good key r) (fixed : A.Fixed) (v : u.Valid) (a : u.Ticket) (d : Bool)
    {Q : Network u (NodeName u)} (hq : (A.active r).Agree Q (A.name r) (Naming.P u) (R u) (key d))
    (hw : Q.want v a (A.name r (key d))) : A.Earn v a (block u (u.phase a) r) (key d) := by
  intro s he Q' hq'
  have hp : u.phase a ≤ Naming.P u := (u.phase_lt _).le
  have hr : Network.window u ≤ R u := by unfold R; omega
  obtain ⟨e,he'⟩ := (h _ hp).permute he
  have hh := fixed.agree hp (congrArg (· / H u) he) hq'
  have agree := (hq.less hp hr).compare hh (fun i hi =>
    he' i (A.region_sub key _ r d (((A.active r).edges _).grow _ hr hi)))
  have eq := he' (key d) (A.region_sub key _ r d (((A.active r).edges _).root _ _))
  exact eq ▸ (Network.local_want v a agree).mp hw

end Legs.Decoration
end OAI.Geometry.Hirsch.Layer.Board
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Frequency
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Legs.Decoration

open Naming

variable {u : Dials} {X : Type} {L : Legs u X} (A : L.Decoration) (key : Bool → X) (p : ℕ)

theorem few (fixed : A.Fixed) (hp : p ≤ Naming.P u) :
    (A.failures key p).card * H u ≤ M u ^ 2 * N u := by
  let fail := fun j => (A.failures key p).filter fun r => block u p r.val / H u = j
  have each : ∀ j, (fail j).card ≤ M u^2 * length u p := by
    intro j
    by_cases hem : (fail j).Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hem]
    obtain ⟨r,hr⟩ := hem
    have eq := (Finset.mem_filter.mp hr).2
    let S := A.region key p r
    let idx := fun t : X × X => sInf {m | A.Break m t.1 t.2}
    let cover := fun t => Finset.univ.filter fun s : Radii u => block u p s = block u p (idx t)
    have sub : fail j ⊆ (S ×ˢ S).biUnion cover := by
      intro s hs
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hs
      have hh := (Finset.mem_filter.mp hs).2
      unfold Calm at hh
      rw [fixed.region hp (he.trans eq.symm)] at hh
      push Not at hh
      obtain ⟨x,hx,y,hy,m,hm,hbreak⟩ := hh
      have hid : idx (x,y) = m := A.unique_break (Nat.sInf_mem (s := {m | A.Break m x y}) ⟨m,hbreak⟩) hbreak
      exact Finset.mem_biUnion.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hid,hm]⟩⟩
    have bound := Finset.card_biUnion_le_card_mul (S ×ˢ S) cover _ (fun t _ => card_block u p _)
    refine ((Finset.card_le_card sub).trans bound).trans ?_
    rw [Finset.card_product,pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (A.region_bound key p r) (A.region_bound key p r))
  let parents := Finset.range (H u ^ p)
  have sub : A.failures key p ⊆ parents.biUnion fail := fun r hr =>
    Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr (parent_lt u p hp r),Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  have high := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul parents fail _ (fun j _ => each j))
  calc
    _ ≤ parents.card * (M u^2 * length u p) * H u := Nat.mul_le_mul_right _ high
    _ = _ := by rw [← product u p hp]; simp only [parents,Finset.card_range] <;> ring

theorem frequent (fixed : A.Fixed) :
    N u ≤ 2*(Finset.univ.filter (A.Good key)).card := by
  let bad := Finset.univ.filter fun r => ¬A.Good key r
  let stages := Finset.range (Naming.P u+1)
  have incl : bad ⊆ stages.biUnion (A.failures key) := by
    intro r hr
    have h := (Finset.mem_filter.mp hr).2
    unfold Good at h; push Not at h
    obtain ⟨p,hp,hn⟩ := h
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  have high : bad.card * H u ≤ (Naming.P u+1)*(M u^2*N u) := by
    calc
      _ ≤ (∑ p ∈ stages, (A.failures key p).card)*H u :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card incl).trans Finset.card_biUnion_le)
      _ ≤ ∑ _ ∈ stages, M u^2*N u := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun p hp => A.few key p fixed (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
      _ = _ := by simp [stages]
  have small : 2*bad.card ≤ N u := by
    apply Nat.le_of_mul_le_mul_right _ (Hpos u)
    calc
      _ = 2*(bad.card*H u) := by ring
      _ ≤ 2*((Naming.P u+1)*(M u^2*N u)) := Nat.mul_le_mul_left _ high
      _ ≤ _ := by unfold H; nlinarith
  have split := Finset.card_filter_add_card_filter_not (s := Finset.univ) (A.Good key)
  simp only [Finset.card_univ,Fintype.card_fin] at split
  change _ + bad.card = N u at split
  omega

end OAI.Geometry.Hirsch.Layer.Board.Legs.Decoration
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Occurrences
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer

namespace Law

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem sample (hx : 0 < Fintype.card X) (q : Law Y) (s : Finset X) {E : X × Y → Prop} {b : ℝ}
    (h : ∀ x ∈ s, b ≤ q.prob (fun y => E (x,y))) :
    s.card*b / Fintype.card X ≤ ((uniform hx).tensor q).prob E := by
  rw [tensor_prob]
  unfold mean
  calc
    _ = ∑ _ ∈ s, (Fintype.card X : ℝ)⁻¹*b := by simp <;> ring
    _ ≤ ∑ x ∈ s, (uniform hx).mass x * q.prob (fun y => E (x,y)) :=
      Finset.sum_le_sum fun x hx' => mul_le_mul_of_nonneg_left (h x hx') (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg ((uniform hx).nonneg _) (q.positive _))

end Law

namespace Board.Legs.Decoration

open Naming

variable {u : Dials} {X : Type} {L : Legs u X} (A : L.Decoration) (v : u.Valid) (z : Sample u)

variable {A v z}

theorem Pass.propagate {i : X} (h : A.Pass v z i) {Q : Network u (NodeName u)}
    (hq : (A.active z.1).Agree Q (A.name z.1) (Naming.P u) (Network.window u) i) :
    Q.passes v z.2.1 z.2.2 (A.name z.1 i) := by
  obtain ⟨Q',hh,hp⟩ := h
  have hr : Network.window u ≤ R u := by unfold R; omega
  have agree := (hh.cut hr).compare (e := Equiv.refl _) hq (fun _ _ => rfl)
  have hs := (Network.local_pass v z.2.1 agree z.2.2).mp hp
  simpa only [Dials.tables_id,Equiv.refl_apply] using hs

theorem dense_bin (safe : A.Safe) (fixed : A.Fixed) (v : u.Valid) {i : X} (hm : L.w.Middle i)
    (hl : L.w.live i) {r : Radii u} (hr : A.Good (L.w.step i) r) :
    ∃ c : u.History u.h, u.gamma*(u.rate u.h)^2 ≤ v.coin.law.prob (fun x => A.Occurs v (r,c,x) i) := by
  obtain ⟨Q,hQ⟩ := hr.model safe
  let key := fun d => A.name r (L.w.step i d)
  obtain ⟨c,hc⟩ := Q.color v key _ le_rfl
  have hh : ∀ d, L.w.layer (L.w.step i d) = Q.w.layer (key d) :=
    fun d => ((hQ d).cut (show 1 ≤ R u by unfold R; omega)).1
  have place : Q.w.place (key false) = Q.w.place (key true) := by
    unfold Board.place; rw [← hh,← hh]
    exact (L.w.middle_step hm hl false).2.trans (L.w.middle_step hm hl true).2.symm
  have ne : key false ≠ key true := by
    intro he
    have := (hh false).trans ((congrArg Q.w.layer he).trans (hh true).symm)
    have := L.w.east _ hl
    have := L.w.west _ hl
    omega
  refine ⟨c,(Q.pair v c place ne).trans (v.coin.law.mono ?_)⟩
  intro x hx
  refine ⟨hm,hl,fun a ha => hr.earn fixed v a _ (hQ _) (hc a ha),fun d => ⟨Q,hQ d,?_⟩⟩
  cases d
  · exact hx.1
  · exact hx.2

theorem dense (safe : A.Safe) (fixed : A.Fixed) (v : u.Valid) {i : X} (hm : L.w.Middle i)
    (hl : L.w.live i) {chance : ℕ} (hch : 0 < chance)
    (hsize : 2*(u.count : ℝ) ≤ chance*u.gamma*(u.rate u.h)^2) :
    (chance : ℝ)⁻¹ ≤ (law u v).prob (fun z => A.Occurs v z i) := by
  let s := Finset.univ.filter (A.Good (L.w.step i))
  let q := (Law.uniform (colors_pos u)).tensor (v.coin (I := NodeName u)).law
  have hc : 0 < (chance : ℝ) := Nat.cast_pos.mpr hch
  have each : ∀ r ∈ s, 2/(chance : ℝ) ≤ q.prob (fun y => A.Occurs v (r,y) i) := by
    intro r hr
    obtain ⟨c,hh⟩ := dense_bin safe fixed v hm hl (Finset.mem_filter.mp hr).2
    have hb := Law.sample (colors_pos u) v.coin.law {c} (E := fun y => A.Occurs v (r,y) i)
      (b := u.gamma*(u.rate u.h)^2) (by simpa using hh)
    simp only [Finset.card_singleton,Nat.cast_one,one_mul] at hb
    apply le_trans _ hb
    rw [div_le_div_iff₀ hc (Nat.cast_pos.mpr (colors_pos u)),u.card_history]
    unfold Dials.count at hsize; linarith
  apply le_trans _ (Law.sample (radii_pos u) q s each)
  have large : (N u : ℝ) ≤ 2*s.card := by exact_mod_cast A.frequent (L.w.step i) fixed
  rw [le_div_iff₀ (Nat.cast_pos.mpr (radii_pos u)),Fintype.card_fin]
  rw [div_eq_mul_inv]; nlinarith only [mul_le_mul_of_nonneg_left large (inv_nonneg.mpr hc.le)]

end Board.Legs.Decoration
end OAI.Geometry.Hirsch.Layer
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_LiftTrip
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.Board.Legs.Decoration

open Naming

variable {u : Dials} {X : Type} {L : Legs u X} (A : L.Decoration) (v : u.Valid) (z : Sample u)

variable {A v z} {Q : Network u (NodeName u)} {i : X} {d : Bool}

theorem marked (h : (A.round v z).mark i d) : A.Pass v z (L.w.step i d) := by
  obtain ⟨j,hj,ho⟩ := h
  rw [← (L.info _ _ _ hj).2.2.2.2.1]; exact ho.2.2.2 d

theorem marks (prom : ∀ i, A.Promised v i) (hq : A.Models z Q (Network.window u+2) i)
    (h : (A.round v z).mark i d) : (Q.done v z.2.1).round.mark (A.name z.1 i) d := by
  obtain ⟨j,hj,ho⟩ := h
  obtain ⟨hm,hl,_,_,he,_⟩ := L.info _ _ _ hj
  have hmid : Q.w.Middle (A.name z.1 i) := by unfold Middle; rw [← hq.1]; exact hm
  apply Q.marks v hmid (hq.2.1.mp hl)
  intro a ha
  have earn := ho.2.2.1 a ha
  have hp : u.phase a < Naming.P u := u.phase_lt a
  unfold Network.accepts
  split
  · rename_i eq
    subst d
    rw [he] at earn
    obtain ⟨eq,hh⟩ := hq.2.2.1 (u.side a) hl
    rw [← eq]
    exact earn _ rfl Q (hh.less hp.le (Nat.le_succ _))
  · rename_i hn
    have eq : d = !(u.side a) := by cases d <;> cases h : u.side a <;> simp_all
    obtain ⟨hl,he⟩ := prom i a z.1 j (eq ▸ hj) earn
    obtain ⟨eq,hh⟩ := hq.2.2.2 a hp
    rw [← eq]
    obtain ⟨eq',hh'⟩ := hh.2.2.1 (u.side a) hl
    exact ⟨hh.2.1.mp hl,eq' ▸ he _ rfl Q (hh'.less hp.le le_rfl)⟩

theorem lift_move {j : NodeName u} {k : ℕ} (hq : A.Models z Q (k+1) i)
    (hm : (Q.done v z.2.1).round.Move (A.name z.1 i) d j) :
    ∃ y, (A.round v z).Move i d y ∧ A.name z.1 y = j ∧ A.Models z Q k y := by
  have hl := hq.2.1.mpr hm.1
  rcases hm.2 with rfl | hj
  · exact ⟨_,(A.round v z).basic hl d,hq.2.2.1 d hl⟩
  have ne : j ≠ A.name z.1 i := fun he => ((Q.done v z.2.1).round.falls hm).ne (congrArg Q.w.rank he)
  obtain ⟨a,ha,hd,he⟩ := Q.final_fits v _ _ _ _ hj
  obtain ⟨hh,ht⟩ := hq.2.2.2 a ha
  have eq : A.name z.1 ((A i).slot a z.1) = j := hh.trans he
  have hn : (A i).slot a z.1 ≠ i := fun h => ne (eq.symm.trans (congrArg _ h))
  have along := ((A i).valid a z.1).resolve_left hn
  exact ⟨_,⟨hl,.inr ⟨hd.symm ▸ along,hn⟩⟩,eq,ht⟩

theorem lift_trip (prom : ∀ i, A.Promised v i) {b : Budget} {x y : NodeName u} {path : List (NodeName u)} {s : ℕ}
    (ht : (Q.done v z.2.1).round.Trip Set.univ x y b path) (dead : ¬Q.w.live y)
    (allow : ∀ g ∈ path, Q.passes v z.2.1 z.2.2 g → Q.w.place g = s)
    (he : A.name z.1 i = x) (hq : A.Models z Q (Network.window u+2+Network.total u b) i) :
    ∃ j l, ¬L.w.live j ∧ (A.round v z).Trip Set.univ i j b l ∧ ∀ g ∈ l, L.w.place g = s := by
  induction ht generalizing i with
  | nil =>
    have hh := Network.Agree.cut hq (show 1 ≤ _ by omega)
    exact ⟨i,[],fun hl => dead (he ▸ hh.2.1.mp hl),.nil,by simp⟩
  | @go x y endpt d b a path hi hm ha ht ih =>
    subst x
    have spend := Network.total_spend (u := u) (Q.w.bound _) ha
    have hh := Network.Agree.cut hq (show Network.window u+2+Network.total u a+1 ≤ _ by omega)
    obtain ⟨j,hj,he,hq'⟩ := lift_move hh hm
    obtain ⟨k,l,hdead,ht,hgood⟩ := ih dead (fun _ h => allow _ (List.mem_append_right _ h)) he hq'
    refine ⟨k,_,hdead,.go (Set.mem_univ _) hj (hh.1.symm ▸ ha) ht,?_⟩
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    swap
    · exact hgood _ hg
    obtain ⟨hc,rfl⟩ := (A.round v z).charge_mem.mp hg
    obtain ⟨key,hkey⟩ := hh.2.2.1 d hj.1
    have hm := marks prom (hh.cut (by omega)) hc
    have hp := (marked hc).propagate (hkey.cut (by omega))
    have heq := (hkey.cut (show 1 ≤ _ by omega)).place
    exact heq.trans (allow _ (List.mem_append_left _ ((Q.done v z.2.1).round.charge_mem.mpr ⟨hm,key⟩)) hp)

theorem Pass.path (hp : A.Pass v z i) (prom : ∀ i, A.Promised v i) :
    ∃ j l, ¬L.w.live j ∧ (A.round v z).Trip Set.univ i j (flat (u.D u.h).step) l ∧
      ∀ g ∈ l, L.w.place g = L.w.place i := by
  obtain ⟨Q,hq,hh⟩ := hp
  have hn : u.a^u.h ≤ u.a^(u.h+1) := Nat.pow_le_pow_right (by have := v.base; omega) (by omega)
  obtain ⟨_,_,hd,ht,ha⟩ := Stage.final_path hn hh
  have eq := (hq.cut (show 1 ≤ R u by unfold R; omega)).place
  exact lift_trip prom ht hd (fun _ hg hp => (ha _ hg hp).trans eq.symm) rfl
    (hq.cut (Nat.add_le_add_left (Network.total_le u le_rfl) _))

theorem escape (prom : ∀ i, A.Promised v i) (z : Sample u) (hi : L.w.Shore d i) :
    ∃ s ≠ L.w.place i, ∃ j l, ¬L.w.live j ∧ (A.round v z).Trip Set.univ i j (flat (1+(u.D u.h).step)) l ∧
      ∀ g ∈ l, L.w.place g = s := by
  let r := A.round v z
  obtain ⟨l,⟨j,he,ht⟩,ho⟩ := r.spine (Set.mem_univ (L.w.place i)) d
  have hd := (he.resolve_right fun h => h.1 (Set.mem_univ _)).2
  cases l with
  | nil => exact ⟨L.w.place i+1,by omega,j,[],hd,ht.more (fun _ => Nat.le_add_right ..),by simp⟩
  | cons g tail =>
    have h := ho g (by simp)
    have hn := (h.strict hi).ne'
    obtain ⟨u',_,_,hm,he⟩ := h
    obtain ⟨k,l,hd,hh,hs⟩ := (he ▸ marked hm).path prom
    have pre : r.Trip Set.univ i g (flat 1) [g] := Round.Trip.redirect (pre := []) ht
    exact ⟨L.w.place g,fun e => hn ((L.w.same d _ _).mpr e),k,_,hd,pre.append hh,by simpa using hs⟩

end OAI.Geometry.Hirsch.Layer.Board.Legs.Decoration
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.Geometry.Hirsch.Layer.World

open Board

variable {X : Type} {n : ℕ} (w : World X n) (width : ℕ)

variable {w width} {x y : X} {d : Bool}

variable (w width) (base : ℕ) (hw : 3 ≤ width) (hb : 0 < base)

theorem at_real (x : X) : (w.board width base hw hb).place (.inl x) = w.index width base x := by
  change w.height width base (.inl x)/3 = _
  rw [w.height_real]; have := w.offset_small width x; omega

theorem shore_real (hm : w.Blank width x) : ∃ d, (w.board width base hw hb).Shore d (.inl x) := by
  have hh := (w.mid_real width base hw hb x).not.mpr (not_not.mpr hm)
  unfold Middle at hh
  by_cases h : (w.board width base hw hb).layer (.inl x)%3 = 2
  · exact ⟨true,h⟩
  · exact ⟨false,by unfold Shore; simp; omega⟩

variable {u : Dials}

variable {w width base} {occ : X → Prop} {par site k : ℕ}

theorem Permitted.next (h : w.Permitted width base occ site d x) (hm : ¬w.Blank width x) (hl : w.live x) :
    w.Permitted width base occ site d (w.step x d) := fun _ ht => h _ (.go hm hl ht)

theorem Leg.expand (h : w.Leg width d x y) (ok : w.Permitted width base occ site d x)
    (ht : w.Resume width base occ par site d k (.inl y)) : w.Resume width base occ par site d k (.inl x) := by
  induction h with
  | here => exact ht
  | go hm hl h ih =>
    intro hp
    have hp' := (w.same_step hl (fun hh => hm (w.blank_mono (dvd_mul_right ..) hh)) d).trans hp
    exact .go ⟨hp,ok _ (.here hm)⟩ hl (by simp [turn]) (ih (ok.next hm hl) ht hp')

theorem expand_finish (w : World X n) (d : Bool) : ∀ x, w.Permitted width base occ site d x →
    w.Resume width base occ par site d k (w.finish width d x) → w.Resume width base occ par site d k (.inl x) := by
  apply w.induct
  intro x ih ok ht
  rw [finish] at ht
  split at ht
  · exact ht
  rename_i hm
  intro hp
  have good : w.Allowed width base occ par site x := ⟨hp,ok _ (.here hm)⟩
  split at ht
  · rename_i hl
    have hp' := (w.same_step hl (fun hh => hm (w.blank_mono (dvd_mul_right ..) hh)) d).trans hp
    exact .go good hl (by simp [turn]) (ih hl d (ok.next hm hl) ht hp')
  · exact .done good (.inl ‹_›)

theorem expand_dest (blank : ∀ x, w.Blank width x → ¬occ x) (hl : w.awake width base (.inl x))
    (ok : w.Permitted width base occ site d x) (ht : w.Resume width base occ par site d k (w.dest width (.inl x) d)) :
    w.Resume width base occ par site d k (.inl x) := by
  rw [dest] at ht
  split at ht
  · rename_i hb
    obtain ⟨hl,hn⟩ := hl.resolve_left (not_not.mpr hb)
    intro hp
    exact .go ⟨hp,fun h => (blank _ hb h).elim⟩ hl (by simp [turn]) (ht ((w.same_step hl hn d).trans hp))
  · exact w.expand_finish d _ ok ht

end OAI.Geometry.Hirsch.Layer.World
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Potential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Classical

namespace OAI.Geometry.Hirsch.Layer.World

open Board Naming

variable {X : Type} {n : ℕ} {u : Dials} {v : u.Valid} {w : World X n} {width : ℕ} {hw : 3 ≤ width}
  (A : (w.legs width v hw).Decoration) (z : Sample u)

theorem blank_free (x : X) (hb : w.Blank width x) : ¬occurs A z x :=
  fun hh => (w.mid_real width (u.a^u.h) hw (pow_pos (by have := v.base; omega) _) x).mp hh.1 hb

theorem permits {x : X} {d : Bool} {s : ℕ}
    (hh : ∀ g ∈ (A.round v z).charge (.inl x) d, (w.legs width v hw).w.place g = s) :
    w.Permitted width (u.a^u.h) (occurs A z) s d x := by
  intro y hy ho
  let r := A.round v z
  let b := (w.legs width v hw).w
  have hm : r.mark (.inl x) d := ⟨.inl y,hy,ho⟩
  have key := hh _ (r.charge_mem.mpr ⟨hm,rfl⟩)
  have eq := (b.middle_step (r.middle _ _ hm).1 (r.middle _ _ hm).2 d).2
  have he : b.place (.inl x) = w.index width (u.a^u.h) x := w.at_real width (u.a^u.h) hw (pow_pos (by have := v.base; omega) _) x
  exact (congrArg (· % (u.a^u.h)) hy.info.2.2.1).trans (he.symm.trans (eq.symm.trans key))

theorem expand {i j : Compressed X} {b : Budget} {path : List (Compressed X)} {par s : ℕ}
    (ht : (A.round v z).Trip Set.univ i j b path) (hd : ¬(w.legs width v hw).w.live j)
    (hh : ∀ g ∈ path, (w.legs width v hw).w.place g = s) :
    ∀ e, w.Resume width (u.a^u.h) (occurs A z) par s e (Board.Network.total u b) i := by
  induction ht with
  | @nil i b =>
    intro e
    rcases i with x | t
    swap
    · exact True.intro
    have hb : w.Blank width x := by_contra (fun h => hd (.inl h))
    have hs : w.Stop width (u.a^u.h) x := by
      by_cases hl : w.live x
      · exact .inr (by_contra fun hn => hd (.inr ⟨hl,hn⟩))
      · exact .inl hl
    exact fun hp => .done ⟨hp,fun h => (blank_free A z _ hb h).elim⟩ hs
  | @go i j k d b a path hi hm ha ht ih =>
    have cost := Board.Network.total_spend (u := u) ((w.legs width v hw).w.bound _) ha
    have tail := ih hd (fun _ h => hh _ (List.mem_append_right _ h)) d
    intro e
    rcases i with x | t
    swap
    · exact True.intro
    have ok := permits A z (fun _ h => hh _ (List.mem_append_left _ h))
    have walk : w.Resume width (u.a^u.h) (occurs A z) par s d (Board.Network.total u a) (.inl x) := by
      rcases hm with ⟨hl,rfl | hj⟩
      · exact expand_dest (blank_free A z) hl ok tail
      · rcases j with y | t
        · exact Leg.expand hj.1 ok tail
        · exact hj.1.elim
    exact fun hp => ((walk hp).redirect e).more cost

theorem potential (v : u.Valid) (w : World X n) (width : ℕ) (hw : 3 ≤ width) {chance : ℕ}
    (hch : 0 < chance) (hsize : 2*(u.count : ℝ) ≤ chance*u.gamma*(u.rate u.h)^2) :
    Nonempty (w.Potential (law u v) chance (turns u) width (u.a^u.h)) := by
  let base := u.a^u.h
  have hb : 0 < base := pow_pos (by have := v.base; omega) _
  let L := w.legs width v hw
  obtain ⟨A,safe,fixed,prom⟩ := Board.Legs.Decoration.exists_decoration L v
  refine ⟨⟨fun x => {z | occurs A z x},?_,?_⟩⟩
  · intro x hx
    exact Board.Legs.Decoration.dense safe fixed v ((w.mid_real width base hw hb x).mpr hx) (.inl hx) hch hsize
  intro x hx z
  obtain ⟨d,hd⟩ := w.shore_real width base hw hb hx
  obtain ⟨s,hs,j,l,hdead,ht,hh⟩ := Board.Legs.Decoration.escape prom z hd
  let par := w.block (width*base) x
  have h := expand A z (par := par) ht hdead hh false rfl
  have one : ∀ y, w.block (width*base) y = par → w.index width base y + base*par = w.block width y := by
    intro y he
    rw [← he,w.parent]; exact Nat.mod_add_div _ _
  have he : L.w.place (.inl x) = w.index width base x := w.at_real width base hw hb x
  refine ⟨s + base*par,fun h => hs (by rw [he]; have := one x rfl; omega),?_⟩
  refine (h.more (Board.Network.total_le u le_rfl)).mono ?_ (fun _ h => h)
  rintro y ⟨hy,ho⟩
  exact ⟨hy,fun hh => (one y hy).symm.trans (congrArg (· + base*par) (ho hh))⟩

end OAI.Geometry.Hirsch.Layer.World

namespace OAI.Geometry.Hirsch.Layer

theorem primary : PrimaryLemma := by
  intro m hm
  obtain ⟨u,b,bits,chance,v,hb,hi,hc,he,hkey,hs,hsize⟩ := Dials.choose m hm
  refine ⟨b,bits,chance,World.turns u,hb,hi,hc,hkey,hs,Board.Naming.Sample u,inferInstance,Board.Naming.law u v,?_⟩
  rw [he]
  exact fun _ _ w width hw => w.potential v width hw hc hsize

end OAI.Geometry.Hirsch.Layer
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

/-- The numerical layers used to drive the clock construction. -/
theorem Layer.numericalLayers : Layer.NumericalLayers :=
  Layer.numerical_of_primary Layer.primary

/-- The scheduler that supplies the clock and slack requests. -/
theorem scheduler_oai : SchedulerTheorem :=
  Layer.scheduler_of_layers (Layer.layers_of_numerical Layer.numericalLayers)

end OAI.Geometry.Hirsch
end
end

theorem solution : type_of% @OAI.Geometry.Hirsch.scheduler_oai := @OAI.Geometry.Hirsch.scheduler_oai
