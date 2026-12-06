-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.TakeExclusion.head_not_takePrime
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:57:02.49599+00:00
-- url     : https://prove2.me/submissions/f209210c-702c-4f07-af90-405575090708

import Definitions.hex_82.hex_65.Def_Tile_Construction_Labels_SelExhaustion
import Definitions.hex_44.hex_9c.Def_Tile_Construction_Take_LastClosed
import Definitions.hex_b0.hex_76.Def_Tile_Construction_Native_SelectClassifierInverse
import Definitions.hex_29.hex_08.Def_Tile_Construction_Passes_Fup_StockCodes_grp
import Definitions.hex_8f.hex_8e.Def_Tile_Construction_Take_Prime
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Basic
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
import Init.Data.Char.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Prelude
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.Lemmas
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Lemmas
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Ext
import Init.SizeOf
import Init.Tactics
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelClasses
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- A property proved for arbitrary descriptor constructors holds at the
actual absolute lookup index. This gives exact preimage bounds when a
distinguished descriptor constructor exists only at its prescribed index. -/
theorem lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).get? i = some x) : P (lo + i) x := by
  induction t generalizing i with
  | leaf => simp [render, IndexTree.T.get?] at h
  | @node lo nl nr l v r hl hr =>
      simp only [render, IndexTree.T.get?, render_size] at h
      split_ifs at h with hlt heq
      · exact hl h
      · have hx : f (lo + nl) v = x := Option.some.inj h
        subst x
        simpa only [heq] using hf (lo + nl) v
      · have hp := hr h
        have hi : lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hp

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

/-- Transfer a constructor property through the actual public array
representation, retaining the absolute ordinal of the lookup. -/
theorem array_lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).toList.toArray[i]? = some x) : P (lo + i) x := by
  rw [array_lookup_eq] at h
  exact lookup_property f P hf t h

end LocatedTree

end Tile.Checker



end

-- source: Tile.Checker.CBPDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.CBPDescriptor

/-- The shape theorem is over constructors, independent of every array. -/
theorem Template.shape {odd : Bool} {i : Nat} (d : Template odd i) :
    TemplateShape odd i (Template.render i d) := by
  cases d with
  | nonStore ar km h body => exact Or.inl ⟨ar, km, h, body, rfl⟩
  | store role => exact Or.inr ⟨role, rfl, rfl⟩

/-- The CBP template namespace premise follows from the same constructors
that establish the store-class alternatives. -/
theorem Template.namespaced {odd : Bool} {i : Nat} (d : Template odd i) :
    ∃ rest, (Template.render i d).2.2 = "c43-r1-BF0:" ++ rest := by
  cases d with
  | nonStore ar km h body =>
      refine ⟨h.suffix ++ body, ?_⟩
      simp only [Template.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | store role => exact ⟨role.body, rfl⟩

/-- The public-array variant uses actual erasure, never an assumed equality
between a new descriptor and an old literal array. -/
theorem template_array_shape {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    TemplateShape odd i value := by
  simpa only [Nat.zero_add] using LocatedTree.array_lookup_property Template.render
      (TemplateShape odd)
    (fun _ d => d.shape) t h

/-- Namespace preservation also applies directly to the public arrays. -/
theorem template_array_namespaced {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest := by
  exact LocatedTree.array_lookup_property Template.render
    (fun _ value => ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest)
    (fun _ d => d.namespaced) t h

/-- Every private spelling is generated by one of the original allowed
namespace forms. This theorem does not traverse a generated private array. -/
theorem Private.namespaced (d : Private) :
    (∃ rest, d.render = "c43-r1-BF0:" ++ rest) ∨
    (∃ rest, d.render = "c43-r1-FUP0:" ++ rest) ∨
    d.render = lftText false ∨ d.render = lftText true := by
  cases d with
  | nonStore h body =>
      refine Or.inl ⟨h.suffix ++ body, ?_⟩
      simp only [Private.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | fup body => exact Or.inr (Or.inl ⟨body, rfl⟩)
  | lft odd => cases odd <;> simp [Private.render]

/-- A public private-array lookup has an actual descriptor preimage. The
consumer may eliminate its three constructors to recover both namespace and
non-store-head alternatives, without ASCII assumptions on its payload. -/
theorem private_array_descriptor {n : Nat}
    (t : LocatedTree (fun _ => Private) 0 n) {i : Nat} {value : String}
    (h : (t.render (fun _ d => d.render)).toList.toArray[i]? = some value) :
    ∃ d : Private, value = d.render := by
  exact LocatedTree.array_lookup_property (fun _ d => d.render)
    (fun _ value => ∃ d : Private, value = d.render)
    (fun _ d => ⟨d, rfl⟩) t h

end Tile.Checker.CBPDescriptor



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

/-- A prefix admitting no start, followed by a string avoiding the first byte. -/
theorem noStartIn_append {p q pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoStartIn p pat) (hq : NoByte (pat.toByteArray[0]'h0) q) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_right (by omega)]
    intro he
    exact hq _ _ (by simpa using Option.some.inj he)

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- **Exactly one match.** If no match of `pat` starts in `A` or in `B`, then
`(A ++ (pat ++ B)).replace pat r = A ++ (r ++ B)`. -/
theorem replace_one (A pat B r : String) (hpat : pat ≠ "")
    (hA0 : 0 < A.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize)
    (hA : NoStartIn A pat) (hB : NoStartIn B pat) :
    (A ++ (pat ++ B)).replace pat r = A ++ (r ++ B) := by
  let s := (A ++ (pat ++ B)).toSlice
  have he : s.copy = A ++ (pat ++ B) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ B := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < A.utf8ByteSize
    exact hA0
  have hpost : finish < s.endPos := by
    change (A ++ pat).utf8ByteSize < (A ++ (pat ++ B)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ B).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (A ++ pat).toByteArray ++ B.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ B).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq hqe
    have hqi : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hqe' : q.offset.byteIdx < (A ++ pat).toByteArray.size + B.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ (pat ++ B)).utf8ByteSize := hqe
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s B _ hB _ q hqi hqe'
    intro i hi
    rw [key1, getElem?_pos ((A ++ pat).toByteArray ++ B.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos B.toByteArray i hi, ByteArray.getElem_append_right (by omega)]
    congr 2
    omega
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (A ++ (pat ++ B)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq]

/-- **No match.** -/
theorem replace_none (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoStartIn s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      apply noMatch_of_noStartIn pat hpat s.toSlice s 0 hn _ q (Nat.zero_le _)
        (by simp only [String.size_toByteArray]; omega)
      intro i hi
      rw [String.copy_toSlice, Nat.zero_add]
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- Kept prefix of a search (the kept-prefix part of the `Tile.Construction.Return.RetReplacePrefix`
argument). -/
theorem keep_from (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [output]⟩
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    exact ⟨r ++ output r xs, by simp [output, chunk]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨tail, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨tail, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      refine ⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab),
        ← String.append_assoc, slice_concat]

/-- A search with no match in `[pos, bound)` and a match `[bound, finish)` renders the slice
`[pos, bound)`, then the replacement, then the rendering of a valid search from `finish`. -/
theorem output_hit (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound finish : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q)
    (hm : IsLongestMatchAt pat bound finish) :
    ∃ ys, IsValidSearchFrom pat finish ys ∧
      output r xs = (s.slice pos bound hb).copy ++ (r ++ output r ys) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact False.elim ((Std.not_lt_of_ge finish.le_endPos) hm.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    have hbf : b = finish := hab.eq hm
    subst hbf
    refine ⟨xs, hv, ?_⟩
    simp [output, chunk]
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨ys, hys, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨ys, hys, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      exact False.elim (hnom bound hb hlt hm.matchesAt)

/-- **Prefix kept.** No match starts in `p`, so every replacement keeps `p`. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
    rw [he, String.toByteArray_append]
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < p.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s p 0 hn _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key, Nat.zero_add,
      getElem?_pos (p.toByteArray ++ tail.toByteArray) i (by rw [ByteArray.size_append]; omega),
      getElem?_pos p.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨rest, hr⟩ := keep_from pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Hit, then prefix kept.** No match starts in `A`; `pat` follows; no match starts in `Q`.
The rendering is `A`, the replacement, then `Q` and an unknown remainder. -/
theorem replace_hit_keep (A pat Q T r : String) (hpat : pat ≠ "")
    (hA : NoStartIn A pat) (hQ : NoStartIn Q pat) :
    ∃ T', (A ++ (pat ++ (Q ++ T))).replace pat r = A ++ (r ++ (Q ++ T')) := by
  let s := (A ++ (pat ++ (Q ++ T))).toSlice
  have he : s.copy = A ++ (pat ++ (Q ++ T)) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ (Q ++ T) := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have he'' : s.copy = ((A ++ pat) ++ Q) ++ T := he'.trans (String.append_assoc ..).symm
  let bound2 := Slice.Pos.ofEqAppend he''
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hfb : finish ≤ bound2 := by
    change (A ++ pat).utf8ByteSize ≤ (A ++ pat ++ Q).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = ((A ++ pat) ++ Q).toByteArray ++ T.toByteArray := by
    rw [he'', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < bound2 → ¬ MatchesAt pat q := by
    intro q hq hq2
    have hlo : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hhi : q.offset.byteIdx < (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ pat ++ Q).utf8ByteSize := hq2
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s Q _ hQ _ q hlo hhi
    intro i hi
    have hsz : ((A ++ pat) ++ Q).toByteArray.size =
        (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      simp [String.toByteArray_append, ByteArray.size_append]
    rw [key1, getElem?_pos (((A ++ pat) ++ Q).toByteArray ++ T.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos Q.toByteArray i hi, ByteArray.getElem_append_left (by omega)]
    simp only [String.toByteArray_append]
    rw [ByteArray.getElem_append_right (by simp)]
    congr 2
    simp
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨ys, hys, hout⟩ := output_hit pat r hpat s s.startPos bound finish _ hv
    (Slice.Pos.startPos_le _) hno1 hm
  obtain ⟨T', hT'⟩ := keep_from pat r hpat s finish bound2 ys hys hfb hno2
  refine ⟨T', ?_⟩
  have hQ' : (s.slice finish bound2 hfb).copy = Q := by
    have hh := slice_concat s s.startPos finish bound2 (Slice.Pos.startPos_le _) hfb
    rw [Slice.slice_startPos, Slice.slice_startPos,
      (Slice.Pos.splits_ofEqAppend he'').copy_sliceTo_eq,
      (Slice.Pos.splits_ofEqAppend he').copy_sliceTo_eq] at hh
    exact (String.append_right_inj (A ++ pat)).mp hh
  rw [replace_of_certificate _ pat r hpat _ hv, hout, hT', hQ', Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StoreSpellingGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

/-- The heads carry no `{`, `B` or `F` byte. -/
theorem qHeads_noByte : ∀ qc ∈ qHeads, NoByte 123 (String.ofList qc) ∧
    NoByte 66 (String.ofList qc) ∧ NoByte 70 (String.ofList qc) := by
  decide +kernel

/-- Each head is prefix-incomparable with `:north[north17[base,store[`. -/
theorem qHeads_sep : ∀ qc ∈ qHeads, ¬ qc <+: storeChars ∧ ¬ storeChars <+: qc := by
  decide +kernel

/-- The variable fields of a store shape carry no `{`, `B`, `F` byte, and the first three
no comma. -/
theorem storeShapes_fields (odd : Bool) : ∀ sh ∈ storeShapes odd,
    (NoByte 123 (String.ofList sh.2.1) ∧ NoByte 66 (String.ofList sh.2.1) ∧
      NoByte 70 (String.ofList sh.2.1) ∧ ',' ∉ sh.2.1) ∧
    (NoByte 123 (String.ofList sh.2.2.1) ∧ NoByte 66 (String.ofList sh.2.2.1) ∧
      NoByte 70 (String.ofList sh.2.2.1) ∧ ',' ∉ sh.2.2.1) ∧
    (NoByte 123 (String.ofList sh.2.2.2.1) ∧ NoByte 66 (String.ofList sh.2.2.2.1) ∧
      NoByte 70 (String.ofList sh.2.2.2.1) ∧ ',' ∉ sh.2.2.2.1) ∧
    (NoByte 123 (String.ofList sh.2.2.2.2) ∧ NoByte 66 (String.ofList sh.2.2.2.2) ∧
      NoByte 70 (String.ofList sh.2.2.2.2)) := by
  cases odd <;> decide +kernel

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StoreDescriptorCases
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Checker.CBPDescriptor

/-- Each non-store constructor selects one of the original fourteen heads. -/
theorem descriptor_head_mem (head : Head) : head.text.toList ∈ qHeads := by
  cases head <;> decide

/-- Membership is about the twenty fixed grammar alternatives, not the
2110 dictionary entries or their generated positions. -/
theorem descriptor_store_mem {odd : Bool} (role : StoreRole odd) :
    descriptorStoreShape role ∈ storeShapes odd := by
  cases role <;> decide

/-- The same role renders the exact original store fields. -/
theorem descriptor_store_text {odd : Bool} (role : StoreRole odd) :
    role.text.toList =
      shapeChars (descriptorStoreShape role).2.1 (descriptorStoreShape role).2.2.1
        (descriptorStoreShape role).2.2.2.1 (descriptorStoreShape role).2.2.2.2 := by
  cases role <;> decide

/-- The exact old template-case conclusion follows directly from the
constructor shape, without asserting a Boolean ASCII validator. -/
theorem descriptor_template_cases (odd : Bool) (c ar : Nat) (km : Bool) (t : String)
    (h : TemplateShape odd c (ar, km, t)) :
    (∃ qc ∈ qHeads, ∃ R, t = "c43-r1-BF0" ++ String.ofList qc ++ R) ∨
    (∃ sh ∈ storeShapes odd, sh.1 = c ∧ ar = 2 ∧ km = false ∧
      t.toList = shapeChars sh.2.1 sh.2.2.1 sh.2.2.2.1 sh.2.2.2.2) := by
  rcases h with ⟨ar', km', head, body, he⟩ | ⟨role, hi, he⟩
  · refine Or.inl ⟨head.text.toList, descriptor_head_mem head, body, ?_⟩
    have ht := congrArg (fun value : Nat × Bool × String => value.2.2) he
    simpa using ht
  · refine Or.inr ⟨descriptorStoreShape role, descriptor_store_mem role, hi.symm,
      congrArg (fun value : Nat × Bool × String => value.1) he,
      congrArg (fun value : Nat × Bool × String => value.2.1) he, ?_⟩
    have ht := congrArg (fun value : Nat × Bool × String => value.2.2) he
    change t = role.text at ht
    rw [ht]
    exact descriptor_store_text role

/-- The exact old private-case conclusion is independent of payload bytes. -/
theorem descriptor_private_cases (descriptor : Private) :
    (∃ qc ∈ qHeads, ∃ R, descriptor.render = "c43-r1-BF0" ++ String.ofList qc ++ R) ∨
    (∃ R, descriptor.render = "c43-r1-FUP0" ++ R) ∨
    (∃ R, descriptor.render = "c43-r1-n" ++ R) := by
  cases descriptor with
  | nonStore head body =>
      exact Or.inl ⟨head.text.toList, descriptor_head_mem head, body, by simp [Private.render]⟩
  | fup body =>
      refine Or.inr (Or.inl ⟨":" ++ body, ?_⟩)
      change ("c43-r1-FUP0" ++ ":") ++ body = "c43-r1-FUP0" ++ (":" ++ body)
      exact String.append_assoc
  | lft odd =>
      right; right
      cases odd
      · exact ⟨"orth[north17[base,lo[e,e:kLFT1.H,3]]]", rfl⟩
      · exact ⟨"orth[north17[base,lo[o,o:kLFT1.H,3]]]", rfl⟩

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- The exact template-case conclusion used by Class, Bit, and StockSpell. -/
theorem template_lookup_cases (odd : Bool) (c ar : Nat) (km : Bool) (t : String)
    (h : (if odd then oddTemplates else evenTemplates)[c]? = some (ar, km, t)) :
    (∃ qc ∈ qHeads, ∃ R, t = "c43-r1-BF0" ++ String.ofList qc ++ R) ∨
    (∃ sh ∈ storeShapes odd, sh.1 = c ∧ ar = 2 ∧ km = false ∧
      t.toList = shapeChars sh.2.1 sh.2.2.1 sh.2.2.2.1 sh.2.2.2.2) := by
  apply descriptor_template_cases
  cases odd
  · exact template_array_shape evenTemplatesDescTree h
  · exact template_array_shape oddTemplatesDescTree h

/-- The exact private-case conclusion used by both Class and Bit. -/
theorem private_lookup_cases (odd : Bool) (j : Nat) (v : String)
    (h : (if odd then oddPrivate else evenPrivate)[j]? = some v) :
    (∃ qc ∈ qHeads, ∃ R, v = "c43-r1-BF0" ++ String.ofList qc ++ R) ∨
    (∃ R, v = "c43-r1-FUP0" ++ R) ∨ (∃ R, v = "c43-r1-n" ++ R) := by
  have hd : ∃ descriptor : Private, v = descriptor.render := by
    cases odd
    · exact private_array_descriptor evenPrivateDescTree h
    · exact private_array_descriptor oddPrivateDescTree h
  obtain ⟨descriptor, rfl⟩ := hd
  exact descriptor_private_cases descriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- Both original quantified obligations follow from the shared descriptor
constructors and actual public-array lookups. -/
theorem cbpCodebookNamespaced : CBPCodebookNamespaced := by
  constructor
  · intro odd i value h
    cases odd
    · exact template_array_namespaced evenTemplatesDescTree h
    · exact template_array_namespaced oddTemplatesDescTree h
  · intro odd i value h
    have hd : ∃ descriptor : Private, value = descriptor.render := by
      cases odd
      · exact private_array_descriptor evenPrivateDescTree h
      · exact private_array_descriptor oddPrivateDescTree h
    obtain ⟨descriptor, rfl⟩ := hd
    exact descriptor.namespaced

end Tile.Construction.Passes.Cbp.DescriptorFacts



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem wrapU_eq (d : Fin 4) (raw : String) :
    wrapU d raw = "c43-r1-BF" ++ toString d.val ++ ":north[north17[base," ++ raw ++ "]]" := by
  apply String.toList_injective
  simp [wrapU, Tile.Construction.Labels.SourceSpell.pfx, Tile.Construction.Labels.SourceSpell.rlab,
      Tile.Construction.Labels.SourceSpell.lab,
    String.startsWith_string_iff, String.toList_append, List.append_assoc]

/-- The characters of a store label, field by field. -/
theorem storeLabelU_toList (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    (storeLabelU d p bp s t).toList =
      ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] ++ ((toString d.val).toList ++
        (storeChars ++ (p.text.toList ++ (',' :: (p.text.toList ++ (':' :: 'k' ::
          (s.text.toList ++ (',' :: '0' :: ',' :: ((bitTextU bp).toList ++ (',' ::
          (p.text.toList ++ (':' :: 'k' :: (t.text.toList ++ (',' ::
          ((tailText p).toList ++ [']', ']', ']']))))))))))))))) := by
  unfold storeLabelU
  rw [wrapU_eq]
  cases p <;>
    first
      | (simp [Tile.Construction.Labels.SourceSpell.lab, stateSpellU, String.toList_append, storeChars,
          String.intercalate_cons_cons, String.intercalate_singleton, tailText]; done)
      | (simp [Tile.Construction.Labels.SourceSpell.lab, stateSpellU, String.toList_append, storeChars,
          String.intercalate_cons_cons, String.intercalate_singleton, tailText,
          Tile.Construction.Labels.SourceSpell.Parity.text]; done)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

/-- A station name carries no `{`, `B` or `F` byte. -/
theorem stateText_noByte (s : StateName) :
    NoByte 123 s.text ∧ NoByte 66 s.text ∧ NoByte 70 s.text := by
  cases s with
  | q n =>
    exact ⟨NoByte.append (by decide) (noByte_toString 123 (by decide) n),
      NoByte.append (by decide) (noByte_toString 66 (by decide) n),
      NoByte.append (by decide) (noByte_toString 70 (by decide) n)⟩
  | sel | al | pa | out => exact ⟨by decide, by decide, by decide⟩

/-- `Tile.Construction.Passes.Delay.SpellingFields.nat_separator_absent`, for the comma. -/
theorem comma_not_mem_toString (n : Nat) : ',' ∉ (toString n).toList := by
  intro hm
  have hd : (',').isDigit := Nat.isDigit_of_mem_toDigits (b := 10)
    (by omega) (by omega) (by simpa using hm)
  exact absurd hd (by decide)

/-- A station name has no comma
(`Tile.Construction.Native.CommonSelectSourceDecoder.StateName.comma_free`). -/
theorem stateText_comma (s : StateName) : ',' ∉ s.text.toList := by
  cases s with
  | q n =>
    simpa [StateName.text, String.toList_append] using comma_not_mem_toString n
  | sel | al | pa | out => decide

theorem parity_comma (p : Tile.Construction.Labels.SourceSpell.Parity) : ',' ∉ p.text.toList := by
  cases p <;> decide

theorem bitTextU_comma (bp : Bool) : ',' ∉ (bitTextU bp).toList := by
  cases bp <;> decide

/-- `Tile.Construction.Passes.Delay.SpellingFields.list_separator_inj`, for characters. -/
theorem sep_inj (sep : Char) :
    ∀ (a b c d : List Char), sep ∉ a → sep ∉ c → a ++ sep :: b = c ++ sep :: d →
      a = c ∧ b = d
  | [], b, [], d, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _, x :: xs, _, _, hc, h => by
      have he : sep = x := (List.cons.inj h).1
      exact False.elim (hc (by simp [he]))
  | x :: xs, _, [], _, ha, _, h => by
      have he : x = sep := (List.cons.inj h).1
      exact False.elim (ha (by simp [he]))
  | x :: xs, b, y :: ys, d, ha, hc, h => by
      obtain ⟨hxy, htail⟩ := List.cons.inj h
      obtain ⟨hp, hs⟩ := sep_inj sep xs b ys d (fun hm => ha (List.mem_cons_of_mem x hm))
        (fun hm => hc (List.mem_cons_of_mem y hm)) htail
      exact ⟨by rw [hxy, hp], hs⟩

/-- Two lists with prefix-incomparable heads are different. -/
theorem prefix_contra {a b c d : List Char} (h : a ++ b = c ++ d) (h1 : ¬ a <+: c)
    (h2 : ¬ c <+: a) : False := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hc, -⟩ | ⟨c', ha, -⟩
  · exact h1 ⟨a', hc.symm⟩
  · exact h2 ⟨c', ha.symm⟩

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem noStartIn_append' {p q pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoStartIn p pat) (hq : NoByte b q) :
    NoStartIn (p ++ q) pat :=
  noStartIn_append h0 hp (hb ▸ hq)

/-- A prefix avoiding the first byte, followed by a string admitting no start. -/
theorem noStartIn_append_left {p q pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) (hq : NoStartIn q pat) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_left (by omega), hb]
    intro he
    exact hp i h (by simpa using Option.some.inj he)
  · obtain ⟨k, hk, hik, hne⟩ := hq (i - p.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

theorem h0BF : 0 < "BF0".toByteArray.size := by decide

theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide

theorem h0FUP : 0 < "FUP0".toByteArray.size := by decide

theorem hbFUP : "FUP0".toByteArray[0]'h0FUP = 70 := by decide

theorem h0P0 : 0 < "{0}".toByteArray.size := by decide

theorem hbP0 : "{0}".toByteArray[0]'h0P0 = 123 := by decide

theorem h0P1 : 0 < "{1}".toByteArray.size := by decide

theorem hbP1 : "{1}".toByteArray[0]'h0P1 = 123 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

/-- A prefix with no start of `BF0` or `FUP0` is kept. -/
theorem side_keep (d : Fin 4) (P R : String) (hB : NoStartIn P "BF0")
    (hF : NoStartIn P "FUP0") : ∃ R', sideSpell d (P ++ R) = P ++ R' := by
  unfold sideSpell
  obtain ⟨R1, h1⟩ := replace_keep P R "BF0" ("BF" ++ toString d.val) (by decide) hB
  rw [h1]
  exact replace_keep P R1 "FUP0" _ (by decide) hF

/-- `c43-r1-BF0` and a head `Q` without `B`, `F`: the side changes and the head is kept. -/
theorem side_bf (d : Fin 4) (Q R : String) (hB : NoByte 66 Q) (hF : NoByte 70 Q) :
    ∃ R', sideSpell d ("c43-r1-BF0" ++ Q ++ R) =
      "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold sideSpell
  have e : "c43-r1-BF0" ++ Q ++ R = "c43-r1-" ++ ("BF0" ++ (Q ++ R)) := by
    rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide]
    simp only [String.append_assoc]
  rw [e]
  obtain ⟨T1, h1⟩ := replace_hit_keep "c43-r1-" "BF0" Q R ("BF" ++ toString d.val) (by decide)
    (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF hB)
  rw [h1]
  have e2 : "c43-r1-" ++ (("BF" ++ toString d.val) ++ (Q ++ T1)) =
      ("c43-r1-" ++ ("BF" ++ toString d.val) ++ Q) ++ T1 := by
    simp only [String.append_assoc]
  rw [e2]
  exact replace_keep _ T1 "FUP0" _ (by decide)
    (noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) hF)

/-- `c43-r1-FUP0`: the side changes, keeping `c43-r1-F`. -/
theorem side_fup (d : Fin 4) (R : String) :
    ∃ R', sideSpell d ("c43-r1-FUP0" ++ R) = "c43-r1-F" ++ R' := by
  unfold sideSpell
  obtain ⟨R1, h1⟩ := replace_keep "c43-r1-FUP0" R "BF0" ("BF" ++ toString d.val) (by decide)
    (by decide +kernel)
  rw [h1]
  have e : "c43-r1-FUP0" ++ R1 = "c43-r1-" ++ ("FUP0" ++ ("" ++ R1)) := by
    rw [show ("c43-r1-FUP0" : String) = "c43-r1-" ++ "FUP0" by decide]
    simp only [String.append_assoc, String.empty_append]
  rw [e]
  obtain ⟨T1, h2⟩ := replace_hit_keep "c43-r1-" "FUP0" "" R1 ("FUP" ++ toString d.val)
    (by decide) (by decide +kernel) (by decide +kernel)
  rw [h2]
  refine ⟨"UP" ++ toString d.val ++ T1, ?_⟩
  rw [show ("c43-r1-F" : String) = "c43-r1-" ++ "F" by decide,
    show ("FUP" : String) = "F" ++ "UP" by decide]
  simp only [String.append_assoc, String.empty_append]

/-- The first eight characters of a store label. -/
theorem storeLabelU_head8 (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    ∃ X, (storeLabelU d p bp s t).toList = ['c', '4', '3', '-', 'r', '1', '-', 'B'] ++ X := by
  rw [storeLabelU_toList]
  exact ⟨_, rfl⟩

/-- A kept prefix incomparable with `c43-r1-B`. -/
theorem kept_ne (d : Fin 4) (P R : String) (hB : NoStartIn P "BF0") (hF : NoStartIn P "FUP0")
    (h1 : ¬ P.toList <+: ['c', '4', '3', '-', 'r', '1', '-', 'B'])
    (h2 : ¬ ['c', '4', '3', '-', 'r', '1', '-', 'B'] <+: P.toList)
    (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool) (s t : StateName) :
    sideSpell d (P ++ R) ≠ storeLabelU d p bp s t := by
  intro h
  obtain ⟨R', hR'⟩ := side_keep d P R hB hF
  obtain ⟨X, hX⟩ := storeLabelU_head8 d p bp s t
  have hl := congrArg String.toList h
  rw [hR', hX, String.toList_append] at hl
  exact prefix_contra hl h1 h2

/-- The invalid-code fallback is not a store label. -/
theorem invalid_ne (d : Fin 4) (n : Nat) (p : Tile.Construction.Labels.SourceSpell.Parity)
    (bp : Bool)
    (s t : StateName) :
    sideSpell d ("~CBP-invalid:" ++ toString n) ≠ storeLabelU d p bp s t := by
  rw [show ("~CBP-invalid:" : String) = "~" ++ "CBP-invalid:" by decide, String.append_assoc]
  exact kept_ne d "~" _ (by decide +kernel) (by decide +kernel) (by decide) (by decide) p bp s t

/-- A `c43-r1-n…` entry is not a store label. -/
theorem lft_ne (d : Fin 4) (R : String) (p : Tile.Construction.Labels.SourceSpell.Parity)
    (bp : Bool)
    (s t : StateName) : sideSpell d ("c43-r1-n" ++ R) ≠ storeLabelU d p bp s t :=
  kept_ne d "c43-r1-n" R (by decide +kernel) (by decide +kernel) (by decide) (by decide) p bp s t

/-- A `c43-r1-FUP0…` entry is not a store label. -/
theorem fup_ne (d : Fin 4) (R : String) (p : Tile.Construction.Labels.SourceSpell.Parity)
    (bp : Bool)
    (s t : StateName) : sideSpell d ("c43-r1-FUP0" ++ R) ≠ storeLabelU d p bp s t := by
  intro h
  obtain ⟨R', hR'⟩ := side_fup d R
  obtain ⟨X, hX⟩ := storeLabelU_head8 d p bp s t
  have hl := congrArg String.toList h
  rw [hR', hX, String.toList_append] at hl
  exact prefix_contra hl (by decide) (by decide)

/-- A `c43-r1-BF0` spelling with a `qHeads` head is not a store label. -/
theorem head_ne (d : Fin 4) (qc : List Char) (hq : qc ∈ qHeads) (R : String)
    (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool) (s t : StateName) :
    sideSpell d ("c43-r1-BF0" ++ String.ofList qc ++ R) ≠ storeLabelU d p bp s t := by
  intro h
  obtain ⟨-, hnB, hnF⟩ := qHeads_noByte qc hq
  obtain ⟨R', hR'⟩ := side_bf d (String.ofList qc) R hnB hnF
  have hl := congrArg String.toList h
  rw [hR', storeLabelU_toList] at hl
  simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
  rw [← List.append_assoc, show "c43-r1-".toList ++ "BF".toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] by decide] at hl
  obtain ⟨h1, h2⟩ := qHeads_sep qc hq
  exact prefix_contra (List.append_cancel_left (List.append_cancel_left hl)) h1 h2

/-- A store-shaped template, split at its placeholders. -/
theorem shape_split (p0 r w tl : List Char) (t : String) (ht : t.toList = shapeChars p0 r w tl) :
    t = ("c43-r1-BF0" ++ headS (String.ofList p0)) ++ ("{0}" ++
      (midS (String.ofList p0) (String.ofList r) (String.ofList w) ++
        ("{1}" ++ endS (String.ofList tl)))) := by
  apply String.toList_injective
  rw [ht]
  simp [shapeChars, bf0Chars, headS, midS, endS, String.toList_append]

theorem NoB.append {x y : String} (hx : NoB x) (hy : NoB y) : NoB (x ++ y) :=
  ⟨NoByte.append hx.1 hy.1, NoByte.append hx.2.1 hy.2.1, NoByte.append hx.2.2 hy.2.2⟩

theorem noB_comma : NoB "," := by decide

theorem noB_colk : NoB ":k" := by decide

theorem noB_close : NoB "]]]" := by decide

theorem noB_store : NoB (String.ofList storeChars) := by decide +kernel

theorem noB_headS {P0 : String} (h : NoB P0) : NoB (headS P0) :=
  noB_store.append (h.append (noB_comma.append (h.append noB_colk)))

theorem noB_midS {P0 R W : String} (hP : NoB P0) (hR : NoB R) (hW : NoB W) :
    NoB (midS P0 R W) :=
  noB_comma.append (hR.append (noB_comma.append (hW.append (noB_comma.append
    (hP.append noB_colk)))))

theorem noB_endS {TL : String} (h : NoB TL) : NoB (endS TL) :=
  noB_comma.append (h.append noB_close)

theorem pos_midS (P0 R W X : String) : 0 < (midS P0 R W ++ X).utf8ByteSize := by
  unfold midS
  rw [String.append_assoc]
  exact pos_append_left _ (by decide)

theorem pos_endS (TL : String) : 0 < (endS TL).utf8ByteSize := by
  unfold endS
  exact pos_append_left _ (by decide)

theorem pos_headS (P0 X : String) : 0 < (headS P0 ++ X).utf8ByteSize := by
  unfold headS
  rw [String.append_assoc]
  exact pos_append_left _ (by decide +kernel)

/-- **The side-`d` spelling of a store-shaped template, exactly.** -/
theorem store_spell (d : Fin 4) (P0 R W TL x y : String) (hP : NoB P0) (hR : NoB R)
    (hW : NoB W) (hT : NoB TL) (hx : NoB x) (hy : NoB y) :
    sideSpell d (((("c43-r1-BF0" ++ headS P0) ++ ("{0}" ++ (midS P0 R W ++
        ("{1}" ++ endS TL)))).replace "{0}" x).replace "{1}" y) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++
        (headS P0 ++ (x ++ (midS P0 R W ++ (y ++ endS TL))))) := by
  have hH := noB_headS hP
  have hM := noB_midS hP hR hW
  have hE := noB_endS hT
  have hA1 : NoByte 123 ("c43-r1-BF0" ++ headS P0) := NoByte.append (by decide) hH.1
  rw [replace_one _ "{0}" _ x (by decide) (pos_append_left _ (by decide)) (pos_midS _ _ _ _)
    (noStartIn_of_noByte' 123 h0P0 hbP0 hA1)
    (noStartIn_append_left 123 h0P0 hbP0 hM.1
      (noStartIn_append' 123 h0P0 hbP0 (by decide +kernel) hE.1))]
  have e2 : ("c43-r1-BF0" ++ headS P0) ++ (x ++ (midS P0 R W ++ ("{1}" ++ endS TL))) =
      (("c43-r1-BF0" ++ headS P0) ++ x ++ midS P0 R W) ++ ("{1}" ++ endS TL) := by
    simp only [String.append_assoc]
  rw [e2, replace_one _ "{1}" _ y (by decide)
    (pos_append_left _ (pos_append_left _ (pos_append_left _ (by decide)))) (pos_endS _)
    (noStartIn_of_noByte' 123 h0P1 hbP1 (NoByte.append (NoByte.append hA1 hx.1) hM.1))
    (noStartIn_of_noByte' 123 h0P1 hbP1 hE.1)]
  unfold sideSpell
  have e3 : (("c43-r1-BF0" ++ headS P0) ++ x ++ midS P0 R W) ++ (y ++ endS TL) =
      "c43-r1-" ++ ("BF0" ++ (headS P0 ++ (x ++ (midS P0 R W ++ (y ++ endS TL))))) := by
    rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide]
    simp only [String.append_assoc]
  have hB : NoB (headS P0 ++ (x ++ (midS P0 R W ++ (y ++ endS TL)))) :=
    hH.append (hx.append (hM.append (hy.append hE)))
  rw [e3, replace_one "c43-r1-" "BF0" _ _ (by decide) (by decide) (pos_headS _ _)
    (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF hB.2.1)]
  apply replace_none _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) hB.2.2

/-- **Fields.** A store-shaped spelling equal to a store label has the label's parity letter,
read field `0` and the label's tail. -/
theorem store_fields (d : Fin 4) (p0 r w tl : List Char) (x y : String)
    (hp0 : ',' ∉ p0) (hr : ',' ∉ r) (hw : ',' ∉ w) (hx : ',' ∉ x.toList)
    (hy : ',' ∉ y.toList)
    (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool) (s t : StateName)
    (h : "c43-r1-" ++ (("BF" ++ toString d.val) ++
        (headS (String.ofList p0) ++ (x ++ (midS (String.ofList p0) (String.ofList r)
          (String.ofList w) ++ (y ++ endS (String.ofList tl)))))) =
      storeLabelU d p bp s t) :
    p0 = p.text.toList ∧ r = ['0'] ∧ tl = (tailText p).toList := by
  have hl := congrArg String.toList h
  rw [storeLabelU_toList] at hl
  simp [headS, midS, endS, String.toList_append] at hl
  obtain ⟨h1, hl⟩ := sep_inj ',' _ _ _ _ hp0 (parity_comma p) hl
  obtain ⟨-, hl⟩ := sep_inj ',' (p0 ++ ':' :: 'k' :: x.toList) _
    (p.text.toList ++ ':' :: 'k' :: s.text.toList) _ (by simp [hp0, hx])
    (by simp [parity_comma, stateText_comma])
    (by simpa only [List.append_assoc, List.cons_append] using hl)
  obtain ⟨h3, hl⟩ := sep_inj ',' r _ ['0'] _ hr (by decide)
    (by simpa only [List.cons_append, List.nil_append] using hl)
  obtain ⟨-, hl⟩ := sep_inj ',' w _ (bitTextU bp).toList _ hw (bitTextU_comma bp) hl
  obtain ⟨-, hl⟩ := sep_inj ',' (p0 ++ ':' :: 'k' :: y.toList) _
    (p.text.toList ++ ':' :: 'k' :: t.text.toList) _ (by simp [hp0, hy])
    (by simp [parity_comma, stateText_comma])
    (by simpa only [List.append_assoc, List.cons_append] using hl)
  exact ⟨h1, h3, List.append_cancel_right hl⟩

/-- Parity letter `p`, read field `0` and the tail of `p` occur only at the store classes. -/
theorem storeShapes_class (odd : Bool) : ∀ sh ∈ storeShapes odd,
    ∀ p ∈ [Tile.Construction.Labels.SourceSpell.Parity.e,
        Tile.Construction.Labels.SourceSpell.Parity.o],
      sh.2.1 = p.text.toList → sh.2.2.1 = ['0'] → sh.2.2.2.2 = (tailText p).toList →
        sh.1 = storeClassU odd false ∨ sh.1 = storeClassU odd true := by
  cases odd <;> decide +kernel

/-- What `nativeSpell?` can return. -/
theorem nativeSpell_some (odd : Bool) (l : Label) (v : String) (h : nativeSpell? odd l = some v) :
    (∃ (ar : Nat) (km : Bool) (t : String),
      (if odd then oddTemplates else evenTemplates)[l.1]? = some (ar, km, t) ∧
      ((ar = 0 ∧ v = t) ∨ (ar = 1 ∧ ∃ x : String, v = t.replace "{0}" x) ∨
        (ar = 2 ∧ ∃ x y : String, (km = false → x ∈ stationNames ∧ y ∈ stationNames) ∧
          v = (t.replace "{0}" x).replace "{1}" y))) ∨
    (∃ j : Nat, (if odd then oddPrivate else evenPrivate)[j]? = some v) := by
  unfold nativeSpell? at h
  generalize (if odd then oddTemplates else evenTemplates) = T at h ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P at h ⊢
  dsimp only at h
  split at h
  · rename_i ar km t ht
    left
    refine ⟨ar, km, t, ht, ?_⟩
    split at h
    · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, -, hx⟩ := h
      exact Or.inr (Or.inl ⟨rfl, x, (Option.some.inj hx).symm⟩)
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, hv⟩ := h
      refine Or.inr (Or.inr ⟨rfl, x, y, fun hk => ?_, (Option.some.inj hv).symm⟩)
      subst hk
      simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
      exact ⟨Array.mem_of_getElem? hx, Array.mem_of_getElem? hy⟩
    · cases h
  · right
    split at h
    · exact ⟨_, h⟩
    · cases h

theorem stationNames_text {x : String} (h : x ∈ stationNames) :
    ∃ s : StateName, x = s.text := by
  unfold stationNames at h
  obtain ⟨s, -, hs⟩ := Array.mem_map.mp h
  exact ⟨s, hs.symm⟩

/-- **`SpellStoreClass`, grammar form.** If the side-`d` spelling of a SELECT label of parity
`odd` is a store label, its class code is a store class of parity `odd`. -/
theorem spellStoreClassU (odd : Bool) (d : Fin 4) (l : Label)
    (p : Tile.Construction.Labels.SourceSpell.Parity)
    (bp : Bool) (s t : StateName) (h : spell d (odd, l) = storeLabelU d p bp s t) :
    ∃ bp', l.1 = storeClassU odd bp' := by
  unfold spell at h
  cases hv : nativeSpell? odd l with
  | none =>
    rw [hv, Option.getD_none] at h
    exact absurd h (invalid_ne d l.1 p bp s t)
  | some v =>
    rw [hv, Option.getD_some] at h
    rcases nativeSpell_some odd l v hv with ⟨ar, km, tm, htm, hcase⟩ | ⟨j, hj⟩
    · rcases template_lookup_cases odd l.1 ar km tm htm with
        ⟨qc, hq, R, rfl⟩ | ⟨sh, hsh, hc, har, hkm, hts⟩
      · have hn : NoByte 123 ("c43-r1-BF0" ++ String.ofList qc) :=
          NoByte.append (by decide) (qHeads_noByte qc hq).1
        have n0 := noStartIn_of_noByte' 123 h0P0 hbP0 hn
        have n1 := noStartIn_of_noByte' 123 h0P1 hbP1 hn
        have hkeep : ∃ R', v = "c43-r1-BF0" ++ String.ofList qc ++ R' := by
          rcases hcase with ⟨-, rfl⟩ | ⟨-, x, rfl⟩ | ⟨-, x, y, -, rfl⟩
          · exact ⟨R, rfl⟩
          · exact replace_keep _ R "{0}" x (by decide) n0
          · obtain ⟨R1, h1⟩ := replace_keep _ R "{0}" x (by decide) n0
            rw [h1]
            exact replace_keep _ R1 "{1}" y (by decide) n1
        obtain ⟨R', rfl⟩ := hkeep
        exact absurd h (head_ne d qc hq R' p bp s t)
      · subst har
        subst hkm
        rcases hcase with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, x, y, hxy, rfl⟩
        · cases h0
        · cases h1
        · obtain ⟨hx, hy⟩ := hxy rfl
          obtain ⟨sx, rfl⟩ := stationNames_text hx
          obtain ⟨sy, rfl⟩ := stationNames_text hy
          obtain ⟨⟨P1, P2, P3, Pc⟩, ⟨R1, R2, R3, Rc⟩, ⟨W1, W2, W3, Wc⟩,
            ⟨T1, T2, T3⟩⟩ :=
            storeShapes_fields odd sh hsh
          rw [shape_split _ _ _ _ tm hts, store_spell d _ _ _ _ _ _ ⟨P1, P2, P3⟩
            ⟨R1, R2, R3⟩ ⟨W1, W2, W3⟩ ⟨T1, T2, T3⟩ (stateText_noByte sx)
            (stateText_noByte sy)] at h
          obtain ⟨e1, e2, e3⟩ := store_fields d _ _ _ _ _ _ Pc Rc Wc (stateText_comma sx)
            (stateText_comma sy) p bp s t h
          rcases storeShapes_class odd sh hsh p (by cases p <;> simp) e1 e2 e3 with h' | h'
          · exact ⟨false, hc ▸ h'⟩
          · exact ⟨true, hc ▸ h'⟩
    · rcases private_lookup_cases odd j v hj with
        ⟨qc, hq, R, rfl⟩ | ⟨R, rfl⟩ | ⟨R, rfl⟩
      · exact absurd h (head_ne d qc hq R p bp s t)
      · exact absurd h (fup_ne d R p bp s t)
      · exact absurd h (lft_ne d R p bp s t)

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Native.SelectClassifierInverse
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace

/-- None of the five fixed extras has an upward SELECT store class. -/
theorem extras_store_filter (d : Fin 4) (odd bp : Bool) :
    ((installedData d odd).extras).filter
      (fun t => decide ((t zp).map Prod.fst = some (storeClass odd bp))) = [] := by
  fin_cases d <;> cases odd <;> cases bp <;> rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Stem hit.** If no occurrence of `pat` can start inside `p` and `pat`
follows `p`, the replacement renders exactly `p ++ r` before an unknown
remainder. -/
theorem replace_hit (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ (pat ++ tail)).replace pat r = p ++ (r ++ tail') := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hfo : finish.offset = (p ++ pat).rawEndPos :=
        (Slice.Pos.splits_ofEqAppend he').offset_eq_rawEndPos
    rw [Slice.Pos.le_iff, hbo, hfo]
    simp [String.Pos.Raw.le_iff]
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat' s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmq
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmq
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨_, hhit⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  obtain ⟨rest, hr⟩ := hhit hm.matchesAt
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- Filling a `{0}`/`{1}` placeholder keeps the `c43-r1-BF0:` stem. -/
theorem cbp_fill_pre (x arg needle : String) (hn : needle = "{0}" ∨ needle = "{1}")
    (hx : Pre "c43-r1-BF0:" x) : Pre "c43-r1-BF0:" (x.replace needle arg) := by
  obtain ⟨tail, rfl⟩ := hx
  rcases hn with rfl | rfl
  · exact replace_keep _ tail _ arg (by decide) (by decide)
  · exact replace_keep _ tail _ arg (by decide) (by decide)

/-- Under the codebook certificate, every side-zero spelling the station
parser returns is in a CBP-native class. -/
theorem cbp_native_class (hcb : CBPCodebookNamespaced) (odd : Bool)
    (l : Tile.Construction.Select.Select.Label) (x : String)
    (h : nativeSpell? odd l = some x) : CBPNative x := by
  cases htpl : (if odd then oddTemplates else evenTemplates)[l.1]? with
  | none =>
    simp only [nativeSpell?, htpl] at h
    split at h
    · exact hcb.2 odd _ x h
    · contradiction
  | some t =>
    obtain ⟨arity, keyMode, template⟩ := t
    have ht := hcb.1 odd l.1 (arity, keyMode, template) htpl
    simp only [nativeSpell?, htpl] at h
    generalize (if keyMode then keyNames else stationNames) = names at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst x
      exact Or.inl ht
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at hx
      subst x
      exact Or.inl (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
      simp only [Option.pure_def, Option.some.injEq] at hy
      subst x
      exact Or.inl (cbp_fill_pre _ arg' "{1}" (Or.inr rfl)
        (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht))
    · contradiction

end CBP

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

section Seed

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft cbp_native_class replace_keep replace_hit NoStartIn)

theorem BStem.append {ℓ : String} (h : BStem ℓ) (x : String) : BStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem BStem.not_BFNs {ℓ : String} (h : BStem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  rcases List.prefix_or_prefix_of_prefix hb (prefix_append_str p rest) with h' | h'
  · exact h2 h'
  · exact h1 h'

theorem DigitBF.inj {k k' : Fin 4} {ℓ : String} (h : DigitBF k ℓ) (h' : DigitBF k' ℓ) :
    k = k' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  have h1 : (bfStem ++ toString k.val).toList <+: ℓ.toList := by
    rw [hr]; exact prefix_append_str _ _
  have h2 : (bfStem ++ toString k'.val).toList <+: ℓ.toList := by
    rw [hr']; exact prefix_append_str _ _
  have hlen : (bfStem ++ toString k.val).toList.length ≤
      (bfStem ++ toString k'.val).toList.length := by
    fin_cases k <;> fin_cases k' <;> decide
  have := List.prefix_of_prefix_length_le h1 h2 hlen
  revert this
  fin_cases k <;> fin_cases k' <;> decide

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

theorem noStart_BFk_FUP0 (k : Fin 4) : NoStartIn (bfStem ++ toString k.val) "FUP0" := by
  fin_cases k <;> decide

theorem lit_two_replace_b (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : BSep L) :
    BStem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

theorem sideSpell_class (k : Fin 4) (x : String) (hx : CBPNative x) :
    DigitBF k (sideSpell k x) ∨ BStem (sideSpell k x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · left
    have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString k.val ++ t1) =
        (bfStem ++ toString k.val) ++ t1 := by
      simp only [bfStem, ← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep (bfStem ++ toString k.val) t1 "FUP0"
      ("FUP" ++ toString k.val) (by decide) (noStart_BFk_FUP0 k)
    rw [h2]
    exact ⟨t2, rfl⟩
  · right
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString k.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString k.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString k.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    right
    exact lit_two_replace_b _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

theorem invalid_class (k : Fin 4) (n : Nat) :
    BStem (sideSpell k ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString k.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString k.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

/-- **Station spellings of side `k`** are in the side-`k` namespace or separated from it
(given the codebook certificate `CBPCodebookNamespaced`). -/
theorem spell_class (hcb : CBPCodebookNamespaced) (k : Fin 4) (l : Bool × Label) :
    DigitBF k (spell k l) ∨ BStem (spell k l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact Or.inr (invalid_class k l.2.1)
  | some x => exact sideSpell_class k x (cbp_native_class hcb l.1 l.2 x h)

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Take.LastClosed
section

set_option autoImplicit false

namespace Tile.Construction.Take.LastClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind xp zp)

open Tile.Construction.Native.SelectClassifier (selectData commitKind commitTile renderSelect renderedCommit storeClass installedData)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel SourceWrite StateName wrap_eq)

theorem storeLabel_head (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    ∃ R, storeLabel d p bp s t = storeHead d ++ R := by
  have hlit : ":north[north17[base,store[" = ":north[north17[base," ++ ("store" ++ "[") := by
    decide
  unfold storeLabel
  rw [wrap_eq]
  unfold Tile.Construction.Labels.SourceSpell.lab
  generalize String.intercalate "," _ = I
  exact ⟨I ++ "]" ++ "]]", by simp only [storeHead, hlit, String.append_assoc]⟩

/-- A framed store label of side `d` is `DigitBF d`. -/
theorem storeLabel_digit (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName)
    (j : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.DigitBF d (Tile.Construction.Frames.Frozen.label j
        (storeLabel d p bp s t)) := by
  obtain ⟨R, hR⟩ := storeLabel_head d p bp s t
  refine ⟨":north[north17[base,store[" ++ R ++ Tile.Construction.Frames.Frozen.suffix j, ?_⟩
  unfold Tile.Construction.Frames.Frozen.label
  rw [hR]
  simp only [storeHead, Tile.Construction.Labels.SelExhaustion.bfStem, String.append_assoc]

end Tile.Construction.Take.LastClosed



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Select.SpellStoreClassProved
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellStoreClassProved

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

open Tile.Construction.Native.SelectClassifier (storeClass)

/-- The source store label is its verbatim U4 copy. -/
theorem storeLabel_eq (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    storeLabel d p bp s t = Tile.Construction.Select.StoreSpelling.storeLabelU d p bp s t := rfl

/-- The store class is its verbatim U4 copy. -/
theorem storeClass_eq (odd bp : Bool) :
    storeClass odd bp = Tile.Construction.Select.StoreSpelling.storeClassU odd bp := rfl

/-- **`SpellStoreClass`, both parities.** -/
theorem spellStoreClass (odd : Bool) : Tile.Construction.Take.LastClosed.SpellStoreClass odd := by
  intro d l p bp s t h
  obtain ⟨bp', hb⟩ := Tile.Construction.Select.StoreSpelling.spellStoreClassU odd d l p bp s t
    (h.trans (storeLabel_eq d p bp s t))
  exact ⟨bp', hb.trans (storeClass_eq odd bp').symm⟩

end Tile.Construction.Select.SpellStoreClassProved



end

-- source: Tile.Construction.Passes.Cbp.Static45
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Static45

theorem cbp : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced

end Tile.Construction.Passes.Cbp.Static45



end

-- source: Tile.Construction.Passes.Cbp.TakePrime
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakePrime

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind zp Mode)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName wrap_eq)

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

/-- The CBP frame rotation fixes the upward face. -/
theorem zp_fixed (d : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d).val)).symm zp = zp := by
  fin_cases d <;> rfl

end Tile.Construction.Passes.Cbp.TakePrime



end

-- source: Tile.Construction.Passes.Cbp.TakeExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakeExclusion

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

theorem cbp_store_class (side : Fin 4) (odd : Bool) (t : PTile) (i : Fin 4) (k : Nat)
    (h : Tile.Construction.Take.Prime.TakePrime i k (Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
          t))) :
    side = i ∧ ∃ (l : Label) (bp : Bool), t zp = some l ∧ l.1 = storeClass odd bp := by
  obtain ⟨s, u, -, hz⟩ := h
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Passes.Cbp.TakePrime.zp_fixed,
      GlueLift.liftTile_apply,
    Option.map_map] at hz
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hz
  simp only [Function.comp_apply] at he
  have hdig := Tile.Construction.Take.LastClosed.storeLabel_digit i .e true s u
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex i)
  have hside : side = i := by
    rcases Tile.Construction.Labels.SelExhaustion.spell_class
        Tile.Construction.Passes.Cbp.Static45.cbp side (odd, l) with h1 | h1
    · have h2 : Tile.Construction.Labels.SelExhaustion.DigitBF side
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (Tile.Construction.Family.SelectSpelling.spell side (odd, l))) := h1.append _
      rw [he] at h2
      exact Tile.Construction.Labels.SelExhaustion.DigitBF.inj h2 hdig
    · have h2 : Tile.Construction.Labels.SelExhaustion.BStem
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (Tile.Construction.Family.SelectSpelling.spell side (odd, l))) := h1.append _
      rw [he] at h2
      exact absurd hdig.BFNs h2.not_BFNs
  subst hside
  have hspell : Tile.Construction.Family.SelectSpelling.spell side (odd, l) =
      storeLabel side .e true s u :=
    Tile.Construction.Frames.Frozen.label_injective _ he
  obtain ⟨bp, hcls⟩ := Tile.Construction.Select.SpellStoreClassProved.spellStoreClass odd side l .e
      true s u hspell
  exact ⟨rfl, l, bp, hl, hcls⟩

/-- Every CBP head is one of the installed extras. -/
theorem head_mem (side : Fin 4) (odd : Bool) (key : Nat) :
    (cbpData side odd).head key ∈ (cbpData side odd).extras := by
  fin_cases side <;> cases odd <;>
    simp only [cbpData, Tile.Construction.Family.Select.evenData,
        Tile.Construction.Family.Select.oddData, Tile.Construction.Select.Select.Data.elbow,
      Bool.false_eq_true, if_true, if_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Tile.Construction.Select.Select.BF.data, Tile.Construction.Select.Select.BF1e.data,
          Tile.Construction.Select.Select.BF2e.data,
      Tile.Construction.Select.Select.BF3e.data, Tile.Construction.Select.Select.BF0o.data,
          Tile.Construction.Select.Select.BF1o.data,
      Tile.Construction.Select.Select.BF2o.data, Tile.Construction.Select.Select.BF3o.data] <;>
    first
    | (unfold Tile.Construction.Select.Select.BF.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF.extras])
    | (unfold Tile.Construction.Select.Select.BF1e.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF1e.extras])
    | (unfold Tile.Construction.Select.Select.BF2e.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF2e.extras])
    | (unfold Tile.Construction.Select.Select.BF3e.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF3e.extras])
    | (unfold Tile.Construction.Select.Select.BF0o.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF0o.extras])
    | (unfold Tile.Construction.Select.Select.BF1o.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF1o.extras])
    | (unfold Tile.Construction.Select.Select.BF2o.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF2o.extras])
    | (unfold Tile.Construction.Select.Select.BF3o.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF3o.extras])

/-- **No CBP head tile carries a prime TAKE face.** -/
theorem head_not_takePrime_proof (side : Fin 4) (odd : Bool) (key : Nat) (i : Fin 4) (k : Nat) :
    ¬ Tile.Construction.Take.Prime.TakePrime i k (Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
        ((cbpData side odd).head key))) := by
  intro h
  obtain ⟨-, l, bp, hl, hc⟩ := cbp_store_class side odd _ i k h
  have hm : (cbpData side odd).head key ∈ ((installedData side odd).extras).filter
      (fun v => decide ((v zp).map Prod.fst = some (storeClass odd bp))) :=
    List.mem_filter.mpr ⟨head_mem side odd key, by simp [hl, hc]⟩
  rw [extras_store_filter] at hm
  exact List.not_mem_nil hm

end Tile.Construction.Passes.Cbp.TakeExclusion



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.TakeExclusion in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile) in
open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Platform.StaticContracts in
theorem solution :
    ∀ (side : Fin 4) (odd : Bool) (key : Nat) (i : Fin 4) (k : Nat),
    ¬ Tile.Construction.Take.Prime.TakePrime i k (Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
        ((cbpData side odd).head key))) :=
  @Tile.Construction.Passes.Cbp.TakeExclusion.head_not_takePrime_proof
end
