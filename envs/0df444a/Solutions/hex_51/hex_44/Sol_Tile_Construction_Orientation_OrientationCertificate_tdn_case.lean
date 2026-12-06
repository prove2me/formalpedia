-- Prove2me | solution 1 for Tile.Construction.Orientation.OrientationCertificate.tdn_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T20:03:51.560229+00:00
-- url     : https://prove2.me/submissions/77881363-c768-44be-9b9d-50e8becca450

import Theorems.hex_a7.hex_a7.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_f_lo3
import Theorems.hex_5d.hex_8b.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_N_lo3_ne
import Theorems.hex_f1.hex_36.Thm_Tile_Construction_Passes_Tdn_Lo3NonF_nonF_lo3_zm
import Theorems.hex_b0.hex_d0.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_star_station_internal
import Definitions.hex_7f.hex_3e.Def_Tile_Construction_Orientation_OrientationCertificate
import Theorems.hex_f0.hex_16.Thm_Tile_Construction_Orientation_Tdn_even_head_launch_receiver
import Theorems.hex_46.hex_48.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_star_route
import Theorems.hex_45.hex_bd.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_station_of_incoming_lo3
import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Theorems.hex_75.hex_2f.Thm_Tile_Construction_Prefix_NativeSpell_readerFibreCensus_of
import Theorems.hex_6c.hex_cd.Thm_Tile_Construction_Orientation_Tdn_priv_spell_ne_lo3
import Theorems.hex_94.hex_0a.Thm_Tile_Construction_Orientation_Tdn_station_guide_child
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Tactic.DeriveFintype
import Init.Core
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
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
import Init.Data.Zero
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.Nat.Lemmas
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.GetElem
import Init.Util
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Lean
import Mathlib.Data.List.Infix
import Aesop.Search.Queue
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.String.Lemmas.StringOrder
import Mathlib
import Mathlib.Data.Finset.Card
import Std.Data.String.ToNat
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Vector.Basic
import Init.Ext
import Init.Tactics
import Init.WFExtrinsicFix
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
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
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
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
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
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
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Tactic.SplitIfs
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.IOError
import Init.System.ST
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff
set_option linter.constructorNameAsVariable false

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

-- source: Tile.Checker.Q6LabelDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.Q6LabelDescriptor

/-- Prefix separation survives arbitrary text after the fixed head. -/
theorem separated_append {q h : List Char}
    (hq : ¬ q <+: h ∧ ¬ h <+: q) (tail : List Char) :
    ¬ q <+: h ++ tail ∧ ¬ h ++ tail <+: q := by
  constructor
  · intro hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append h tail) with h1 | h2
    · exact hq.1 h1
    · exact hq.2 h2
  · intro hp
    exact hq.2 ((List.prefix_append h tail).trans hp)

/-- These checks concern only the fixed grammar heads, never dictionary
entries or generated payloads. Each head extends a permitted 16-char stem. -/
theorem Head.prefix (h : Head) : ∃ p ∈ prefixes16, p <+: h.text.toList := by
  cases h <;> decide

/-- Fixed role heads separate from the nine external namespace/interface
heads. The lo role's state-family split supplies its stronger separation. -/
theorem Head.separated (h : Head) :
    ∀ q ∈ premiseStems, ¬ q <+: h.text.toList ∧ ¬ h.text.toList <+: q := by
  cases h <;> decide

/-- A role's fixed head and closing bracket imply all eight old Shape
consequences, for an arbitrary interior payload. -/
theorem ordinary_shape (h : Head) (body : String) :
    Shape (h.text ++ body ++ "]") := by
  obtain ⟨p, hp, rest, hr⟩ := h.prefix
  refine ⟨⟨p, hp, rest ++ body.toList ++ [']'], ?_⟩, ?_, ?_⟩
  · simp only [String.toList_append]
    rw [← hr]
    simp only [List.append_assoc]
    rfl
  · left
    simp [String.toList_append]
  · intro q hq
    simpa only [String.toList_append, List.append_assoc] using
      separated_append (h.separated q hq) (body.toList ++ ("]" : String).toList)

/-- Exact unparameterized spellings have the same grammar properties. -/
theorem descriptor_shape {i : Nat} (d : Descriptor i) : Shape (render i d) := by
  cases d with
  | ordinary _ h body => exact ordinary_shape h body
  | r2Port =>
      refine ⟨⟨"c43-r1-r2-port[]".toList, by decide, "".toList, by decide⟩,
        by decide, by decide⟩
  | continueEven =>
      refine ⟨⟨"c43-r1-reset-sta".toList, by decide, "rt[e,continue]".toList, by decide⟩,
        by decide, by decide⟩
  | continueOdd =>
      refine ⟨⟨"c43-r1-reset-sta".toList, by decide, "rt[o,continue]".toList, by decide⟩,
        by decide, by decide⟩
  | seed =>
      refine ⟨⟨"Q6SER-instance:s".toList, by decide, "eed-link".toList, by decide⟩,
        by decide, by decide⟩

/-- Every actual descriptor-tree lookup satisfies the same shape predicate;
the tree theorem is instantiated with the proved constructor theorem. -/
theorem lookup_shape {n : Nat} (t : LocatedTree Descriptor 0 n)
    {k : Nat} {s : String} (he : (t.render render).get? k = some s) : Shape s := by
  exact LocatedTree.lookup_property render (fun _ s => Shape s)
    (fun _ d => descriptor_shape d) t he

/-- The existing out-of-range convention is kept explicitly. -/
theorem lookup_default_shape {n : Nat} (t : LocatedTree Descriptor 0 n) (k : Nat) :
    ((t.render render).get? k).getD "" = "" ∨
      Shape (((t.render render).get? k).getD "") := by
  cases he : (t.render render).get? k with
  | none => exact Or.inl rfl
  | some s => exact Or.inr (lookup_shape t he)

end Tile.Checker.Q6LabelDescriptor



end

-- source: Tile.Checker.TreeStock
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

variable (N : ℕ)

variable {N}

namespace Stock

variable (s : Stock)

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

variable {s}

variable (s)

variable {s}

variable (s)

variable {s}

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- One exact serializer boundary preserves the installed list, including its
order. Receiver reasoning below this boundary uses only typed constructors. -/
theorem keys_eq : keys = Tile.Construction.Family.FamiliesSmall.legKeys := by decide +kernel

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Prefix.EvenCodebookPremises
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ECodebook

theorem shape_incomparable {s : String} (h : Shape s) {q : List Char} (hq : q ∈ premiseStems) :
    ¬ q <+: s.toList ∧ ¬ s.toList <+: q := h.2.2 q hq

theorem drp_toList : ("c43-r1-DRP:" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'D', 'R', 'P', ':'] := by decide +kernel

theorem seed_toList : ("SEED:" : String).toList = ['S', 'E', 'E', 'D', ':'] := by decide +kernel

theorem tdn_toList : ("c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h',
      '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'T', 'D',
      'N', '.', '1', '2', ',', '3', ']', ']', ']'] := by decide +kernel

theorem port_toList : ("c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h',
      '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6',
      'S', 'E', 'R', '.', 'H', 'E', 'A', 'D', ',', '3', ']', ']', ']'] := by decide +kernel

theorem gate2_toList : ("c43-r1-ret[D,gate]#side" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 't', '[', 'D', ',', 'g', 'a', 't', 'e', ']',
      '#', 's', 'i', 'd', 'e'] := by decide +kernel

theorem gate3_toList : ("c43-r1-win-climb[in]#side" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'w', 'i', 'n', '-', 'c', 'l', 'i', 'm', 'b', '[', 'i',
      'n', ']', '#', 's', 'i', 'd', 'e'] := by decide +kernel

theorem bf_toList : ("c43-r1-BF" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] := by
  decide +kernel

theorem centre_toList : ("c43-r1-R5-centre-port[" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'R', '5', '-', 'c', 'e', 'n', 't', 'r', 'e', '-', 'p',
      'o', 'r', 't', '['] := by decide +kernel

theorem edge_toList : ("c43-r1-edge[R5-apex39," : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'R', '5', '-', 'a', 'p', 'e',
      'x', '3', '9', ','] := by decide +kernel

/-- A codebook entry with `Shape` is prefix-incomparable with each of the nine literal heads. -/
theorem shape_incomparable_str {s : String} (h : Shape s) (q : String)
    (hq : q ∈ ["SEED:", "c43-r1-DRP:", "c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]",
      "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]", "c43-r1-ret[D,gate]#side",
      "c43-r1-win-climb[in]#side", "c43-r1-BF", "c43-r1-R5-centre-port[",
      "c43-r1-edge[R5-apex39,"]) :
    ¬ q.toList <+: s.toList ∧ ¬ s.toList <+: q.toList := by
  apply shape_incomparable h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [seed_toList]; decide
  · rw [drp_toList]; decide
  · rw [tdn_toList]; decide
  · rw [port_toList]; decide
  · rw [gate2_toList]; decide
  · rw [gate3_toList]; decide
  · rw [bf_toList]; decide
  · rw [centre_toList]; decide
  · rw [edge_toList]; decide

namespace Hard

end Hard

namespace BF

end BF

namespace Gate

end Gate

namespace Z

theorem q6eCodebookZStem (H : CodebookShape) : Q6ECodebookZStem := by
  intro k
  rcases H k with h | h
  · exact Or.inr h
  · refine Or.inl ⟨_, "", fun q hq => ?_, String.append_empty.symm⟩
    apply shape_incomparable_str h q
    simp only [zStems, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp

end Z

namespace Centre

end Centre

namespace Edge

end Edge

end Tile.Construction.Prefix.Q6ECodebook



end

-- source: Tile.Construction.Prefix.EvenCodebookDescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ECodebook

/-- Every actual lookup is empty or has the original character-level Shape. -/
theorem codebookShape : CodebookShape := by
  intro k
  exact Tile.Checker.Q6LabelDescriptor.lookup_default_shape
    Tile.Construction.Prefix.EvenLabelData.labelsDescTree k

theorem q6eCodebookZStem : Z.Q6ECodebookZStem := Z.q6eCodebookZStem codebookShape

end Tile.Construction.Prefix.Q6ECodebook



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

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

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem faceF_mono {L L' : List Ent} (h : ∀ x ∈ L, x ∈ L') {en : Ent} {e : Direction 3}
    (hf : FaceF L en e) : FaceF L' en e := by
  rcases hf with h1 | h1 | ⟨l, hl, (⟨hp, n, hn, he⟩ | h2)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inl ⟨hp, n, h n hn, he⟩⟩)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inr h2⟩)

theorem faceOK_sound {en : Ent} {next : Option Ent} {e : Direction 3} {L : List Ent}
    (hn : ∀ n, next = some n → n ∈ L) (h : faceOK en next e = true) : FaceF L en e := by
  unfold faceOK at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨l, ht, ?_⟩
      cases hp : isPriv l
      · rw [hp] at h
        simp only [Bool.false_eq_true, if_false, beq_iff_eq] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [hp] at h
        simp only [if_true] at h
        cases next with
        | none => simp at h
        | some n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact Or.inl ⟨rfl, n, hn n rfl, h.1, h.2⟩

/-- Every entry of a checked station has an admissible receiving label and
the face grammar. -/
theorem stationCk_ents {p : Parity} {b final : Bool} :
    ∀ (pred : Pt) (L : List Ent), stationCk p b final pred L = true →
      ∀ en ∈ L, inOK p b en = true ∧ ∀ e, FaceF L en e
  | _, [], _ => by simp
  | pred, [en], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, fun e => faceOK_sound (by simp) (h.1.2 e (mem_dirs e))⟩
  | pred, en :: en' :: rest, h => by
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, fun e => faceOK_sound (by simp) (h2 e (mem_dirs e))⟩
    · obtain ⟨a, b'⟩ := stationCk_ents en.c (en' :: rest) h4 x hx
      exact ⟨a, fun e => faceF_mono (fun y hy => List.mem_cons_of_mem _ hy) (b' e)⟩

/-- In a list whose private receiving labels are distinct, the search for an
entry's private label finds that entry. -/
theorem find_inLab {L : List Ent} (hnd : (privLabs L).Nodup) {en : Ent} (hen : en ∈ L)
    (hp : isPriv (inLab en) = true) : L.find? (fun x => inLab x == inLab en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLab x = inLab en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_cases hxe : x = en
      · rw [hxe]
      · exfalso
        have hen' : en ∈ xs := by
          rcases List.mem_cons.mp hen with h | h
          · exact absurd h.symm hxe
          · exact h
        have hpx : isPriv (inLab x) = true := hx ▸ hp
        simp only [privLabs, List.map_cons, List.filter_cons, hpx, if_true] at hnd
        have hmem : inLab en ∈ (xs.map inLab).filter isPriv :=
          List.mem_filter.mpr ⟨List.mem_map_of_mem hen', hp⟩
        exact (List.nodup_cons.mp hnd).1 (hx ▸ hmem)
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLab h.symm) hx
        · exact h
      have hnd' : (privLabs xs).Nodup := by
        unfold privLabs at hnd ⊢
        simp only [List.map_cons, List.filter_cons] at hnd
        split_ifs at hnd
        · exact (List.nodup_cons.mp hnd).2
        · exact hnd
      exact ih hnd' hen'

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem loTile_nxt (p : Parity) (n : ℕ) (t : PhysicalTile 3 LL) (h : loTileL p n = some t) :
    allLab isNxt t = true := by
  unfold loTileL at h
  cases p <;> rcases n with _ | _ | _ | n <;>
    simp [loPieceL, evenLoTailL, oddLoTailL] at h <;> subst h <;> decide

theorem guideTile_nxt : ∀ i : Fin 63, allLab isNxt (guideTileL i) = true := by decide

theorem forkTile_nxt : allLab isNxt forkTileL = true := by decide

theorem readerTile_cur : ∀ (b : Bool) (r : Tile.Construction.Passes.Lift.Lft1Reader.Role),
    allLab isCur (readerTileL b r) = true := by decide

attribute [local irreducible] stockG

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem prefix_append_str {p a : String} (h : p.toList <+: a.toList) (b : String) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- **Every Q6SER state name begins with `Q6SER.`** (one case per state constructor). -/
theorem q6ser_name_stem (s : Tile.Construction.Prefix.State.State) :
    ∃ r, Tile.Construction.Prefix.State.sourceName s = "Q6SER." ++ r := by
  have key : ("Q6SER." : String).toList <+: (Tile.Construction.Prefix.State.sourceName
      s).toList := by
    cases s <;>
      simp only [Tile.Construction.Prefix.State.sourceName, ← String.append_assoc,
          String.reduceAppend] <;>
      repeat (first
        | (decide)
        | apply prefix_append_str)
  obtain ⟨t, ht⟩ := key
  refine ⟨String.ofList t, ?_⟩
  calc Tile.Construction.Prefix.State.sourceName s
        = String.ofList (Tile.Construction.Prefix.State.sourceName s).toList :=
            (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Frames.FrozenFamilies
section

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenFamilies

theorem stock_frame (b : Base) (j : Fin 4) :
    (frame b j).stock = (source b).stock.image (Tile.Construction.Frames.Frozen.tile j) :=
  Tile.Construction.Frames.Frozen.stock_family j (source b)

end Tile.Construction.Frames.FrozenFamilies



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

theorem boundary_tail (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k .tailFork) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab allLab_sound tileEqB_sound recvF_eq_of loTile_nxt guideTile_nxt forkTile_nxt readerTile_cur inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem tag_priv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = true) :
    tag j p b l = .prv j p b l := by
  cases l <;> simp_all [isPriv, tag]

theorem tag_nonpriv (j : Pass) (p b b' : Bool) (l : LL) (h : isPriv l = false) :
    tag j p b l = tag j p b' l := by
  cases l <;> simp_all [isPriv, tag]

theorem isPriv_of_cur {l : LL} (h : isCur l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, isPriv]
  | _ => simp_all [isCur, isPriv]

theorem isPriv_of_nxt {l : LL} (h : isNxt l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, isPriv]
  | _ => simp_all [isNxt, isPriv]

/-- A tile carrying only non-private labels is tagged independently of the bit. -/
theorem relabel_tag_of {f : LL → Bool} (hf : ∀ l, f l = true → isPriv l = false)
    {t : PhysicalTile 3 LL} (h : allLab f t = true) (j : Pass) (p b b' : Bool) :
    relabel (tag j p b) t = relabel (tag j p b') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag_nonpriv j p b b' l (hf l hl))

theorem relabel_tag_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_cur) h j p b b'

theorem relabel_tag_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_nxt) h j p b b'

theorem ShapeFacts.ent {p b : Bool} (hF : ShapeFacts p b) :
    ∀ en ∈ entsN p b, inOK (par p) b en = true ∧ ∀ e, FaceF (entsN p b) en e :=
  stationCk_ents parentC _ (hF.ck false)

/-- **The receiving face of every station entry.**  In the context `(j, p, b)`
the global label an entry receives has that entry (tagged) as its unique
receiver, on the entry's receiving face.  By cases on the label: private labels
by the search (distinct private labels); scoped labels by their formula tile,
whose tags agree because reader tiles carry only current-state labels and the
LO tail, guide and fork tiles only next-state labels. -/
theorem recv_in (j : Pass) (p b : Bool) (hF : ShapeFacts p b) (en : Ent) (hen : en ∈ entsN p b) :
    recvTile (tag j p b (inLab en)) = some (relabel (tag j p b) en.t) ∧
      dirG (tag j p b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag_priv _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, if_true, Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag_cur (readerTile_cur false .lu) _ _ _ _
      · simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag_nxt (loTile_nxt (par p) n en.t hr) j p false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag_cur hc j p false b]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      have hn : allLab isNxt en.t = true := by
        cases g with
        | entrance =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | edge i =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | fork =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact forkTile_nxt
      rw [relabel_tag_nxt hn j p false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

theorem dirG_tag_nonpriv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = false) :
    dirG (tag j p b l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag, dirG, dirF]
  | _ => simp_all [isPriv, tag, dirG]

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem spellG_tag (j : Pass) (p b : Bool) (l : LL) : spellG (tag j p b l) = spellN j p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | guide g => cases g <;> rfl
  | _ => rfl

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

/-- The face grammar, kernel-checked on the five fixed blocks. -/
theorem facesOK_true : facesOK = true := by decide +kernel

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem headE_mem {L : List EntR} (h : ∀ x ∈ L, x ∈ allE) : headE L ∈ allE := by
  cases L with
  | nil => exact luE_mem
  | cons x L => exact h x (by simp)

theorem faceOKR_sound {en : EntR} {nx : List EntR} (hnx : ∀ n ∈ nx, n ∈ allE) {e : Direction 3}
    (h : faceOKR en nx e = true) : FaceR en e := by
  unfold faceOKR at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨n, hn, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨n, hnx n hn, h1, by rw [ht, h2]⟩)

theorem facesCk_sound {last : List EntR} (hl : ∀ n ∈ last, n ∈ allE) :
    ∀ L : List EntR, (∀ x ∈ L, x ∈ allE) → facesCk last L = true →
      ∀ en ∈ L, (en.t en.ind).isSome ∧ ∀ e, FaceR en e
  | [], _, _ => by simp
  | [en], _, h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1, fun e => faceOKR_sound hl (h.2 e (mem_dirs e))⟩
  | en :: en' :: rest, hsub, h => by
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.1.1, fun e => faceOKR_sound (by simpa using hsub en' (by simp))
        (h.1.2 e (mem_dirs e))⟩
    · exact facesCk_sound hl (en' :: rest) (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
        h.2 x hx

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

/-- **The route face grammar**: every entry has a non-blank receiving face and
every face is blank, receiving, or producing towards a receiving face. -/
theorem faces_all : ∀ en ∈ allE, (en.t en.ind).isSome ∧ ∀ e, FaceR en e := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := h
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  intro en hen
  simp only [allE, List.mem_append, List.mem_singleton] at hen
  rcases hen with ((((hen | hen) | hen) | hen) | hen) | rfl
  · exact facesCk_sound (by simp [headE_mem sLt, headE_mem sH]) eT sT h1 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLt h2 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLf h3 en hen
  · exact facesCk_sound (by simp [headE_mem sLf, headE_mem sH]) eW sW h4 en hen
  · exact facesCk_sound (by simp [luE_mem]) eH sH h5 en hen
  · exact facesCk_sound (by simp) [luE] (by simp [luE_mem]) h6 luE (by simp)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS allShapesN globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

/-- Q6 north LO states begin with Q6SER, including both parities. -/
theorem q6_north_head (port : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    Head (Tile.Construction.Prefix.Spelling.northPortSpell port) := by
  cases port with
  | lo p s n =>
    obtain ⟨r, hr⟩ := Tile.Construction.Prefix.EvenSourceLabels.q6ser_name_stem s
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase,
      Tile.Construction.Prefix.Spelling.stateSpell, Tile.Construction.Prefix.Spelling.paritySpell]
    cases p <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend] <;> ((
                                                          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                             ← String.append_assoc, String.reduceAppend]
                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The complete Q6 typed spelling grammar, before framing. -/
theorem q6_label_head (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Head (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port => exact q6_north_head port
  | guide a b port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.guidePortSpell] <;> ((
                                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart p key =>
    cases p <;> cases key <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.paritySpell,
        Tile.Construction.Prefix.Spelling.resetKeySpell] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend] <;> ((
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ => dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; ((
                                                                        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- The exact physical renderer preserves the selected query prefix. -/
theorem foreign_query_rendered (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render (g,j)) := by
  have h : QueryStem g := by
    rcases hg with ⟨k,_,rfl⟩ | ⟨s,_,rfl⟩ | ⟨k,_,rfl⟩ |
      ⟨ph,bit,first,final,n,rfl⟩ | rfl
    · exact live_reset_query μ p k
    · exact dormant_reset_query μ p s
    · exact tail_query μ p k
    · exact excursion_query μ p ph bit first final n
    · exact gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

/-- Digit prefixes followed by non-digit delimiters split uniquely. -/
theorem split_delim : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, a.isDigit = true) → (∀ a ∈ y, a.isDigit = true) →
    c.isDigit = false → c'.isDigit = false →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      have hb := hy b (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [h.1] at hc
        simp [hc] at hb
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      have ha := hx a (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [← h.1] at hc'
        simp [hc'] at ha
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_delim (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := String.toList_inj.mp (by simpa using h)
  simpa using h'

@[simp] theorem toDigits_eq_iff (i j : ℕ) : Nat.toDigits 10 i = Nat.toDigits 10 j ↔ i = j :=
  ⟨toDigits_inj, fun h => h ▸ rfl⟩

/-- **Numerals followed by delimiters** (`simp` form). -/
@[simp] theorem toDigits_append_cons (i j : ℕ) (c c' : Char) (r r' : List Char)
    (hc : c.isDigit = false) (hc' : c'.isDigit = false) :
    Nat.toDigits 10 i ++ c :: r = Nat.toDigits 10 j ++ c' :: r' ↔ i = j ∧ c = c' ∧ r = r' := by
  rw [split_delim (digits_isDigit i) (digits_isDigit j) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩; exact ⟨toDigits_inj h, h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

/-- **The last comma before a trailing numeral and `]` splits uniquely.** -/
theorem rsplit_comma {x y : List Char} (i j : ℕ)
    (h : x ++ ',' :: (Nat.toDigits 10 i ++ [']']) = y ++ ',' :: (Nat.toDigits 10 j ++ [']'])) :
    x = y ∧ i = j := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.singleton_append, List.cons_append] at hr
  simp only [List.cons.injEq, true_and] at hr
  have hd : ∀ i : ℕ, ∀ a ∈ (Nat.toDigits 10 i).reverse, a.isDigit = true :=
    fun i a ha => digits_isDigit i a (List.mem_reverse.mp ha)
  have := (split_delim (r := x.reverse) (r' := y.reverse) (c := ',') (c' := ',') (hd i) (hd j)
      (by decide) (by decide)).mp
    (by simpa [List.append_assoc] using hr)
  refine ⟨List.reverse_injective this.2.2, toDigits_inj (List.reverse_injective this.1)⟩

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Prefix.NativeSpell
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NativeSpell

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.PayloadScale (r5C r5M)

/-- The reader tile is installed (the frozen frame-`j` Q6D family). -/
theorem readerTile_mem (j : Fin 4) : readerTile j ∈
    Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  rw [Tile.Construction.Family.Inventory.mem_stock]
  refine ⟨Tile.Construction.Labels.Inventory.Fam.q6d j, ?_⟩
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    change readerTile 0 ∈ Tile.Construction.Family.FamiliesSmall.q6dFamily.stock
    have : readerTile 0 = Tile.Construction.Seed.FirstAttach.firstReaderTile := by
      funext d; rcases d with ⟨a, sg⟩; fin_cases a <;> cases sg <;> rfl
    rw [this]
    rw [Tile.Construction.Family.FamiliesSmall.q6dFamily,
        Tile.Construction.Family.Family.stock_ofList]
    simp [Tile.Construction.Seed.FirstAttach.firstReaderTile,
        Tile.Construction.Family.FamiliesSmall.q6dKeys]
  · change readerTile j ∈ (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
      else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).stock
    rw [if_neg hj, Tile.Construction.Frames.FrozenFamilies.stock_frame]
    refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
    change Tile.Construction.Seed.FirstAttach.firstReaderTile ∈
        Tile.Construction.Family.FamiliesSmall.q6dFamily.stock
    rw [Tile.Construction.Family.FamiliesSmall.q6dFamily,
        Tile.Construction.Family.Family.stock_ofList]
    simp [Tile.Construction.Seed.FirstAttach.firstReaderTile,
        Tile.Construction.Family.FamiliesSmall.q6dKeys]

/-- The old terminal fork keys carry no glue on `−z`. -/
theorem oldFork_zm_none (j : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p Checker.TreeStock.zm =
        none := by
  fin_cases j <;> cases p <;> rfl

/-- The repaired seam keys carry no glue on `−z`. -/
theorem seamFork_zm_none (j : Fin 4) (p : Bool) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p Checker.TreeStock.zm = none := by
  fin_cases j <;> cases p <;> rfl

/-- The reader is not a deleted fork key. -/
theorem readerTile_not_delete6
    (j : Fin 4) : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
    (readerTile j) := by
  rintro ⟨s, q, -, he⟩
  have h := (congrFun he Checker.TreeStock.zm).symm.trans (readerTile_zm j)
  rw [Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldKey, oldFork_zm_none] at h
  cases h

/-- **The reader is installed** in the P5 seam-repaired stock. -/
theorem readerTile_installed (j : Fin 4) : readerTile j ∈
    Tile.Construction.Platform.TileNumbering.installedInventory.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).2
    (Or.inl ⟨readerTile_mem j, readerTile_not_delete6 j⟩)

section Fibre

open Tile.Construction.Model.ServiceInstallLayout (incoming destination readerCell gateCell sideStep)

open Tile.Construction.Seed.StaticFacts (Y₀)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

end Fibre

end Tile.Construction.Prefix.NativeSpell



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

/-- **The TDN key names are injective.** -/
@[simp] theorem keyName_toList_inj (j j' : Pass) :
    (keyName j).toList = (keyName j').toList ↔ j = j' := by
  constructor
  · intro h
    unfold keyName at h
    split_ifs at h with h1 h2 h2
    · simp at h
      exact Fin.ext (by omega)
    · simp at h
    · simp at h
    · exact Fin.ext (by omega)
  · rintro rfl; rfl

/-- **Separation by literal heads.**  If a list of literal tags is pairwise prefix-incomparable,
two tagged lists that agree are headed by the same tag. -/
theorem sep_of_pairwise {tags : List (List Char)}
    (hpw : tags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a)
    {i j : ℕ} (hi : i < tags.length) (hj : j < tags.length) {r r' : List Char}
    (h : tags[i] ++ r = tags[j] ++ r') : i = j := by
  by_cases hne : i = j
  · exact hne
  exfalso
  have h1 : tags[i] <+: tags[j] ++ r' := h ▸ List.prefix_append _ _
  have h2 : tags[j] <+: tags[j] ++ r' := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).1 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).2 h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).2 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).1 h3

/-- The parity letter separates (no case split on the parities in the spelling lemmas). -/
theorem parityName_toList_append_inj (p p' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Tdn.Core.parityName p).toList ++ r =
      (Tile.Construction.Passes.Tdn.Core.parityName p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> dsimp only [Tile.Construction.Passes.Tdn.Core.parityName] <;> simp

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem nonF_or_F (f : Tile.Construction.Labels.Inventory.Fam) : NonF f ∨ ∃ j, f = .f j := by
  cases f with
  | f j => exact Or.inr ⟨j,rfl⟩
  | _ => exact Or.inl trivial

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

theorem intercalate5 (s a b c d e : String) :
    String.intercalate s [a, b, c, d, e] = a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e := rfl

theorem intercalate6 (s a b c d e f : String) :
    String.intercalate s [a, b, c, d, e, f] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f := rfl

theorem intercalate7 (s a b c d e f g : String) :
    String.intercalate s [a, b, c, d, e, f, g] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f ++ s ++ g := rfl

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

@[simp] theorem tdn_bit_toList_inj (b b' : Bool) :
    (Tile.Construction.Passes.Tdn.Core.bitName b).toList =
      (Tile.Construction.Passes.Tdn.Core.bitName b').toList ↔ b = b' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Tdn.Core.bitName]

@[simp] theorem tdn_bit_split (b b' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Tdn.Core.bitName b).toList ++ r =
      (Tile.Construction.Passes.Tdn.Core.bitName b').toList ++ r' ↔ b = b' ∧ r = r' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Tdn.Core.bitName]

/-- The twenty-one heads are pairwise incomparable (210 literal prefix checks). -/
theorem tagsN_pairwise : tagsN.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeL_lt (l : LL) : codeL l < tagsN.length := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [codeL, tagsN]; decide)

theorem codeG_lt (a : GLab) : codeG a < tagsN.length := by
  cases a <;> exact codeL_lt _

/-- **Every local spelling starts with the head of its constructor** (any label, any context;
the shear and `missing` spellings included). -/
theorem spellN_head (j : Pass) (p b : Bool) (l : LL) :
    ∃ r, (spellN j p b l).toList = tagsN[codeL l]'(codeL_lt l) ++ r := by
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  (dsimp only [spellN, spellBase, tagsN, codeL,
     Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
     Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
     Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
     Tile.Construction.Passes.Tdn.Core.shearSpelling,
     Tile.Construction.Passes.Tdn.Station.localLab,
         Tile.Construction.Passes.Tdn.Station.transitionLab,
     Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
     Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab]
   simp) <;> exact ⟨_, rfl⟩

/-- **Every station spelling starts with the head of its constructor.** -/
theorem spellG_head (a : GLab) : ∃ r, (spellG a).toList = tagsN[codeG a]'(codeG_lt a) ++ r := by
  cases a <;> exact spellN_head _ _ _ _

/-- **Equal station spellings come from the same constructor.** -/
theorem codeG_eq {a a' : GLab} (h : (spellG a).toList = (spellG a').toList) :
    codeG a = codeG a' := by
  obtain ⟨r, hr⟩ := spellG_head a
  obtain ⟨r', hr'⟩ := spellG_head a'
  exact sep_of_pairwise tagsN_pairwise (codeG_lt a) (codeG_lt a') (hr ▸ hr' ▸ h)

/-- The store edge separates. -/
theorem storeEdge_toList_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ↔ e = e' := by
  cases e <;> cases e' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

theorem storeEdge_toList_append_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge)
    (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList ++ r =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ++ r' ↔ e = e' ∧ r =
          r' := by
  cases e <;> cases e' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

/-- The bridge direction separates. -/
theorem inout_toList_inj (o o' : Bool) :
    (if o then "out" else "in").toList = (if o' then "out" else "in").toList ↔ o = o' := by
  cases o <;> cases o' <;> simp

theorem inout_toList_append_inj (o o' : Bool) (r r' : List Char) :
    (if o then "out" else "in").toList ++ r = (if o' then "out" else "in").toList ++ r' ↔
      o = o' ∧ r = r' := by
  cases o <;> cases o' <;> simp

/-- A canonical non-shear label has the shape of its code. -/
theorem shp_of_code (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : Shp (codeG a) a := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL]
     first
     | exact ⟨_, _, rfl⟩
     | exact ⟨_, _, _, rfl⟩
     | exact ⟨_, _, _, _, rfl⟩
     | exact ⟨_, _, _, _, _, rfl⟩)

set_option linter.unusedSimpArgs false in
/-- **Injectivity of the base TDN station spelling** on canonical non-shear labels. -/
theorem spellN_inj_base (a a' : GLab) (ha : CanonN a = true) (ha' : CanonN a' = true)
    (hs : NSN a = true) (hs' : NSN a' = true)
    (h : (spellG a).toList = (spellG a').toList) : a = a' := by
  have hsh := shp_of_code a' ha' hs'
  rw [← codeG_eq h] at hsh
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL] at hsh
     first
     | obtain ⟨_, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, _, _, rfl⟩ := hsh
     dsimp only [spellG, spellN, spellBase,
       Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
       Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
       Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
       Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
       Tile.Construction.Passes.Tdn.Station.localLab,
       Tile.Construction.Passes.Tdn.Station.transitionLab,
       Tile.Construction.Passes.Tdn.Station.transitionFields,
       Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
       Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
       List.cons_append, List.nil_append,
       intercalate1, intercalate2, intercalate3, intercalate4, intercalate5, intercalate6,
       intercalate7] at h
     simp (disch := decide) [parityName_toList_append_inj, storeEdge_toList_inj,
       storeEdge_toList_append_inj, inout_toList_inj, inout_toList_append_inj] at h ⊢
     simp_all [Fin.ext_iff])

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

theorem shearN_toList (j : Pass) (p b : Bool) (l : LL) (k : ℕ) :
    (spellG (.prv j p b (.shear l k))).toList =
      "c43-r1-shear[tdn,".toList ++ ((spellG (.prv j p b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellG, spellN, Tile.Construction.Passes.Tdn.Core.shearSpelling]
  simp

/-- The shear code is the code of a shear label only (a reader shear is not canonical, a
private shear is excluded by `NSN`). -/
theorem code_ne_shear (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : codeG a ≠ 19 := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [codeG, codeL]; omega)

theorem shearN_ne (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) (rest : List Char) :
    (spellG a).toList ≠ "c43-r1-shear[tdn,".toList ++ rest := by
  intro h
  obtain ⟨r, hr⟩ := spellG_head a
  have h19 : tagsN[19]'(by decide) = "c43-r1-shear[tdn,".toList := by
    dsimp only [tagsN]; simp
  have h2 : tagsN[codeG a]'(codeG_lt a) ++ r = tagsN[19]'(by decide) ++ rest := by
    rw [h19, ← hr, h]
  exact code_ne_shear a ha hs (sep_of_pairwise tagsN_pairwise (codeG_lt a) (by decide) h2)

/-- **The TDN station spelling is injective on the canonical labels** (outright). -/
theorem spellN_inj (a a' : GLab) (ha : CanonN a = true) (ha' : CanonN a' = true)
    (h : spellG a = spellG a') : a = a' := by
  have h' := congrArg String.toList h
  cases hs : NSN a <;> cases hs' : NSN a'
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    obtain ⟨j', p', b', l', k2, rfl⟩ := shearN_form hs'
    rw [shearN_toList, shearN_toList] at h'
    have h2 := (List.append_cancel_left_eq _ _ _).mp h'
    obtain ⟨hab, rfl⟩ := rsplit_comma k k2 h2
    have hc : ∀ (j : Pass) (p b : Bool) (l : LL) (k : ℕ),
        CanonN (.prv j p b (.shear l k)) = true →
        CanonN (.prv j p b l) = true ∧ NSN (.prv j p b l) = true := by
      intro j p b l k h
      rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _ <;>
        simp_all [CanonN, NSN, privBase]
    have := spellN_inj_base _ _ (hc j p b l k ha).1 (hc j' p' b' l' k ha').1 (hc j p b l k ha).2
      (hc j' p' b' l' k ha').2 hab
    cases this
    rfl
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    rw [shearN_toList] at h'
    exact absurd h'.symm (shearN_ne a' ha' hs' _)
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs'
    rw [shearN_toList] at h'
    exact absurd h' (shearN_ne a ha hs _)
  · exact spellN_inj_base a a' ha ha' hs hs' h'

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

open Tile.Construction.Native.KeyParams (frameTile)

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

theorem key_live (a : Params) : (key a).live = true := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  simp only [hk,DKey.live]

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Tower.StarTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Tower.StarTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

/-- **Lemma ST, inclusion form.** -/
theorem star_fibre_subset_seam (e : Direction 3) (g : String)
    (hN : ∀ u ∈ N, u e ≠ some g) :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) := by
  intro t ht
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre] at ht
  rcases Finset.mem_union.mp ht with h | h
  · exact (Finset.mem_sdiff.mp h).1
  · obtain ⟨hmem, hface⟩ := (mem_newFibre e (some g) t).mp h
    exact absurd hface (hN t hmem)

end Tile.Construction.Tower.StarTransfer



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

theorem StemIn.lit {P : List String} {ℓ : String} (h : ℓ ∈ P) : StemIn P ℓ :=
  ⟨ℓ, h, "", by simp⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

theorem HeadIn.of_stemIn {H : List String} {ℓ : String} (h : StemIn H ℓ) : HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Tdn.StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (northAfter returnAfter)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN tag entsN dirG recv_in allShapesN dirG_tag_nonpriv stationN orderedStationN nativeStationN outerBaseMoveN bridgeTileN northBridgeMovesN returnBridgeMovesN)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab inFace_some LL guidePieceL forkTileL MoveL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem in_some (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    (strTile j p b en en.ind).isSome = true := by
  have h := inFace_some ((allShapesN p b).ent en hen).1
  simp only [strTile, relabel, h, Option.map_some, Option.isSome_some]

end Tile.Construction.Passes.Tdn.StationOrient



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

theorem q6eCodebookZStem : Tile.Construction.Family.AlphabetPresenter.Q6ECodebookZStem :=
  Tile.Construction.Prefix.Q6ECodebook.q6eCodebookZStem

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Passes.Tdn.RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR faces_all spellT roleTileL)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem in_some (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    (rTile j p en en.ind).isSome = true := by
  change ((en.t en.ind).map (spellT j p)).isSome = true
  rw [Option.isSome_map]
  exact (faces_all en hen).1

end Tile.Construction.Passes.Tdn.RouteOrient



end

-- source: Tile.Construction.Family.N1HeadFibre
section

set_option autoImplicit false

namespace Tile.Construction.Family.N1HeadFibre

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Tile3)

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm zp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- Every label of the LEG source grammar is spelled in the `c43-word-` namespace. -/
theorem spell_prefix (l : Tile.Construction.Labels.LegSource.Label) :
    (Tile.Construction.Labels.LegSource.spell l).toList.take 9 = ("c43-word-" : String).toList := by
  cases l <;> (try (rename_i b; cases b)) <;> decide +kernel

/-- Same original LegKeysWord statement, from the LEG key constructors
(`Tile.Construction.Labels.LegSource.keys_eq`): every face of a key is a spelled source label. -/
theorem legKeysWord_native : Tile.Construction.Prefix.ReaderCensus.LegKeysWord := by
  intro t ht e l he
  rw [← Tile.Construction.Labels.LegSource.keys_eq] at ht
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp
    (show t ∈ Tile.Construction.Labels.LegSource.roles.map Tile.Construction.Labels.LegSource.tile
        from ht)
  obtain ⟨g, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e l he
  exact spell_prefix g

/-- The three actual fields, without any carried generated-table premise. -/
theorem readerTables_native : Tile.Construction.Prefix.ReaderCensus.ReaderTables :=
  ⟨Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced,
   Tile.Construction.Family.CodebookPremisesProved.q6eCodebookZStem,
   legKeysWord_native⟩

/-- Original raw-inventory HEAD receiver uniqueness. -/
theorem head_raw_no_extra
    (j : Fin 4) (t : Tile3 String)
    (ht : t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
    (hf : t zm =
      some (Tile.Construction.Family.F0TaggedCore.render
          (Tile.Construction.Prefix.NativeSpell.loHead, j))) :
    t = Tile.Construction.Prefix.NativeSpell.readerTile j :=
  (Tile.Construction.Prefix.NativeSpell.readerFibreCensus_of readerTables_native) j t ht hf

/-- Original full repaired-inventory HEAD receiver uniqueness. -/
theorem head_installed_no_extra
    (j : Fin 4) (t : Tile3 String)
    (ht : t ∈ Tile.Construction.Platform.TileNumbering.installedInventory.stock)
    (hf : t zm =
      some (Tile.Construction.Family.F0TaggedCore.render
          (Tile.Construction.Prefix.NativeSpell.loHead, j))) :
    t = Tile.Construction.Prefix.NativeSpell.readerTile j := by
  have hstock : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := ht
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff t).mp hstock with
    ⟨hraw, _⟩ | ⟨k, par, _, heq⟩
  · exact head_raw_no_extra j t hraw hf
  · subst t
    rw [Tile.Construction.Prefix.NativeSpell.seamFork_zm_none] at hf
    cases hf

end Tile.Construction.Family.N1HeadFibre



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Prefix.StationContact
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

noncomputable section

theorem typed_label_ne_query (l : Label) (turn : Fin 4)
    (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn (labelSpell l) ≠
        Tile.Construction.Family.F0DelayTagged.render (g,j) :=
  ((q6_label_head l).frame turn).ne_query (foreign_query_rendered μ p g hg j)

theorem label_ne_final (l : Label) (turn : Fin 4)
    (a : Params) (j : Fin 4) (d : Direction 3) (lab : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,lab)) :
    Tile.Construction.Frames.Frozen.label turn (labelSpell l) ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered lab j := by
  obtain ⟨ph,bit,first,final,hkey⟩ := key_deposit a
  rw [hkey] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply typed_label_ne_query l turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false,by rfl,rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply typed_label_ne_query l turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- No face of a new deposit tile carries a framed typed station label that
some U5 tile carries. -/
theorem N_no_label (l : Label) (turn : Fin 4) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (Tile.Construction.Frames.Frozen.label turn (labelSpell l)))
    (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn (labelSpell l)) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,lab,hf,_,hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact typed_label_ne_query l turn a.1 a.2.1 _
      (Or.inl ⟨key a,Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a,rfl⟩) j hspell
  · have hold : y ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ hy
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      y hold dy _ hyl hfresh.symm
  · exact label_ne_final l turn a j d lab hf hspell

end

end Tile.Construction.Prefix.StationContact



end

-- source: Tile.Construction.Orientation.ResidueGate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.ResidueGate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

open Tile.Construction.Orientation.Cone (ConeLaw ZmClosed PortFace)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The literal frame-zero odd Q6D reader is the spelled odd HEAD LU. -/
theorem firstReader_eq :
    Tile.Construction.Prefix.Spelling.physicalSpell (Tile.Construction.Prefix.Decrement.reader true
        false) =
      Tile.Construction.Seed.FirstAttach.firstReaderTile := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

theorem readerTile_eq (k : Fin 4) : Tile.Construction.Prefix.NativeSpell.readerTile k =
    ordinaryHead true k := by
  rw [Tile.Construction.Prefix.NativeSpell.readerTile, ordinaryHead, firstReader_eq]

end Tile.Construction.Orientation.ResidueGate



end

-- source: Tile.Construction.Seed.ActualSeedAdmission
section

set_option autoImplicit false

namespace Tile.Construction.Seed.HeadTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The actual typed odd HEAD input label has the existing native seed
launch spelling. Only this literal label and four frame suffixes reduce. -/
theorem head_label_eq (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Prefix.Spelling.labelSpell (.north (.lo true .head 3))) =
      Tile.Construction.Family.F0TaggedCore.render (Tile.Construction.Prefix.NativeSpell.loHead,
          j) := by
  fin_cases j <;> rfl

/-- Existing typed-label separation excludes this native HEAD label from
every face of N. The U5 witness is the already-installed native reader. -/
theorem head_not_on_new (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N) (e : Direction 3) :
    t e ≠ some (Tile.Construction.Family.F0TaggedCore.render
        (Tile.Construction.Prefix.NativeSpell.loHead, j)) := by
  have witness : Tile.Construction.Prefix.NativeSpell.readerTile j zm =
      some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Prefix.Spelling.labelSpell (.north (.lo true .head 3)))) := by
    rw [head_label_eq]
    exact Tile.Construction.Prefix.NativeSpell.readerTile_zm j
  simpa only [head_label_eq] using
    (Tile.Construction.Prefix.StationContact.N_no_label (.north (.lo true .head 3)) j
      (Tile.Construction.Prefix.NativeSpell.readerTile j)
          (Tile.Construction.Prefix.NativeSpell.readerTile_installed j)
      zm witness t ht e)

/-- The full repaired U* HEAD fibre lies in the existing U5 fibre. -/
theorem head_star_fibre_subset (j : Fin 4) (e : Direction 3) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre e
        (some (Tile.Construction.Family.F0TaggedCore.render
            (Tile.Construction.Prefix.NativeSpell.loHead, j))) ⊆
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e
        (some (Tile.Construction.Family.F0TaggedCore.render
            (Tile.Construction.Prefix.NativeSpell.loHead, j))) :=
  Tile.Construction.Tower.StarTransfer.star_fibre_subset_seam e _
    (fun t ht => head_not_on_new j t ht e)

/-- The existing U5 HEAD uniqueness result therefore classifies the
whole attaching tile in U*, rather than merely identifying one port. -/
theorem head_star_no_extra (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : t zm = some (Tile.Construction.Family.F0TaggedCore.render
        (Tile.Construction.Prefix.NativeSpell.loHead, j))) :
    t = Tile.Construction.Prefix.NativeSpell.readerTile j := by
  have h5 := head_star_fibre_subset j zm (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨ht, hf⟩)
  exact Tile.Construction.Family.N1HeadFibre.head_installed_no_extra j t
    (Tile.Construction.Family.Inventory.mem_fibre.mp h5).1 hf

end Tile.Construction.Seed.HeadTransfer

namespace Tile.Construction.Seed.RawSeedHead

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Seed.HeadTransfer

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Seed.RawSeedHead

namespace Tile.Construction.Seed.ActualSeedAdmission

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Seed.ActualSeedAdmission



end

-- source: Tile.Construction.Passes.Tdm.RouteRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp ym)

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow rsplit_comma)

namespace ActualInput

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT beforeBridgeT afterBridgeT shearGoT shearMovesT)

open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain (GoodLabel TileGood YNoLaunch AllGood RawGood)

end ActualInput

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingPassWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

attribute [local irreducible] SourcePiece.moves

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Pt)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR tailForkTileR westTileR middleForkTileR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL roleTileU baseTileL bridgeRoleL crossedL tailTileL lowerTileL headTileL clearAndSetL tile2R)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece StringMove Occurrence plainTile)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

theorem actual_all (en : EntR) (hen : en ∈ actualE) : en∈allE :=
  List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore (StemIn HeadIn Sep)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent inLab inFace_some)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN allShapesN)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Tdm.Core (Pass)

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.History

open Tile.Construction.Prefix.Source

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdm.RouteRegistration



end

-- source: Tile.Construction.Passes.Tdn.RouteReceiving
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab inFace_some relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL spellT)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN allShapesN spellN spellG)

open Tile.Construction.Passes.Tdn.RouteOrient (rTile)

theorem actual_all (en : EntR) (hen : en ∈ actualE) : en ∈ allE :=
  Tile.Construction.Passes.Tdm.RouteRegistration.actual_all en hen

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm xp)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some readerTileL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN allShapesN recv_in spellG)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

theorem seam_ne_prefixed (side : Fin 4) (q : Bool)
    (head tail : String) (f : Fin 4)
    (apart : ∀ s ∈ seamStems, Sep s [head]) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (head ++ tail) := by
  intro equal
  have start : HeadIn [head] head :=
    HeadIn.of_stemIn (StemIn.lit (by simp))
  have incoming := (start.append tail).append (Tile.Construction.Frames.Frozen.suffix f)
  change HeadIn [head] (Tile.Construction.Frames.Frozen.label f (head ++ tail)) at incoming
  rw [← equal] at incoming
  exact not_headIn_of_stemIn apart (seam_grammar side q) incoming

theorem seam_north_label_ne (side : Fin 4) (q : Bool)
    (raw : String) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.northBase
          raw) := by
  have apart := seam_ne_prefixed side q
    "c43-r1-north[north17[base," (raw ++ "]]") f (by decide +kernel)
  change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
    Tile.Construction.Frames.Frozen.label f (("c43-r1-north[north17[base," ++ raw) ++ "]]")
  rw [String.append_assoc]
  exact apart

theorem seam_lo3_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.lo j p 3) := by
  change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
    Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.northBase _)
  exact seam_north_label_ne side q _ f

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

/-- The actual LO3 receiving face selects the complete first TDN station tile
from the original repaired stock. The genuine seed launch on zp is retained. -/
theorem star_lo3 (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (firstLO3 j p) := by
  have old (u : PhysicalTile 3 String)
      (owned : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
      (face : u zm = some (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
      u = Tile.Construction.Frames.Frozen.tile f (firstLO3 j p) := by
    obtain ⟨fam, member⟩ := (Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory)).mp owned
    rcases Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_or_F fam with nonF | ⟨frame,rfl⟩
    · exact (Tile.Construction.Passes.Tdn.Lo3NonF.nonF_lo3_zm fam
        (by intro frame equal; cases equal; exact nonF) u member j p f face).elim
    · exact f_lo3 j p f frame u member face
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨prior,_⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp prior
      with
      ⟨owned,_⟩ | ⟨side,q,_,rfl⟩
    · exact old u owned face
    · by_cases output : zm = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir side
      · rw [output,Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output,Option.some.injEq]
          at face
        exact (seam_lo3_label_ne (side+2) q j p f face).elim
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output side q zm output] at face
        have owned : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
            (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b side)).stock := by
          change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
              (Tile.Construction.Frames.Frozen.family side
              Tile.Construction.FrameZero.Z10BStructural.base).stock
          exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base side q
        exact (Tile.Construction.Passes.Tdn.Lo3NonF.nonF_lo3_zm (.z10b side)
          (by intro jf same; cases same) _ owned j p f face).elim
  · exact (N_lo3_ne j p f u fresh face).elim

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Tdn.RouteReceiving



end

-- source: Tile.Construction.Orientation.Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Tdn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

open Tile.Construction.Orientation.Projection (positive_faces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tileRaw_station (f : Fin 4) (j : Pass) (p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hmem :
        Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile j
        p b en) ∈ starInventory.stock) :
    tileRaw (.station f j p b en hen hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile j p
          b en) := rfl

theorem tileRaw_route (f : Fin 4) (j : Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE)
    (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile j
        p en) ∈ starInventory.stock) :
    tileRaw (.route f j p en hen hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p
          en) := rfl

theorem input_station (f : Fin 4) (j : Pass) (p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hmem :
        Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile j
        p b en) ∈ starInventory.stock) :
    input (.station f j p b en hen hmem) = Tile.Construction.Travel.TrvStationOrient.rot f en.ind :=
        rfl

theorem input_route (f : Fin 4) (j : Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE)
    (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile j
        p en) ∈ starInventory.stock) :
    input (.route f j p en hen hmem) = Tile.Construction.Travel.TrvStationOrient.rot f en.ind := rfl

/-- A frame sends the source face `d` to the framed face `rot f d`, with the framed label. -/
theorem frozen_face (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f d) =
      (T d).map (Tile.Construction.Frames.Frozen.label f) := by
  change Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val) d) = _
  rw [Tile.Construction.Frames.Frozen.tile_apply, Equiv.symm_apply_apply]

/-- Framing preserves nonblankness of a face. -/
theorem frozen_isSome (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    (Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f
        d)).isSome = (T d).isSome := by
  rw [frozen_face, Option.isSome_map]

/-- The frame rotation commutes with the opposite face. -/
theorem rot_opp (f : Fin 4) : ∀ x : Direction 3,
    (Tile.Construction.Travel.TrvStationOrient.rot f x).opposite =
        Tile.Construction.Travel.TrvStationOrient.rot f x.opposite := by
  fin_cases f <;> apply Tile.Checker.TreeStock.Stock.dir_cases <;> decide

/-- The frame rotation fixes the `z` faces. -/
theorem rot_zm (f : Fin 4) : Tile.Construction.Travel.TrvStationOrient.rot f zm = zm := by
  fin_cases f <;> rfl

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f j p b en hen hm => by
      rw [tileRaw_station f j p b en hen hm, input_station f j p b en hen hm, frozen_isSome]
      exact Tile.Construction.Passes.Tdn.StationOrient.in_some j p b en hen
  | .route f j p en hen hm => by
      rw [tileRaw_route f j p en hen hm, input_route f j p en hen hm, frozen_isSome]
      exact Tile.Construction.Passes.Tdn.RouteOrient.in_some j p en
          (Tile.Construction.Passes.Tdn.RouteReceiving.actual_all en hen)

/-- `allE` is the actual route stock plus the launch stand-in `luE`. -/
theorem mem_allE_iff (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) :
    en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE ↔
      en ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE ∨ en =
          Tile.Construction.Passes.Tdn.RouteJ.luE := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.allE,
      Tile.Construction.Passes.Tdn.RouteReceiving.actualE, List.mem_append,
    List.mem_singleton]

/-- The route launch label is the pass hand-off label of the context. -/
theorem launch_label (j : Pass) (p : Bool) :
    Tile.Construction.Passes.Tdn.RouteJ.spellT j p
        Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch =
        Tile.Construction.Passes.Tdn.Core.nextLaunch j p := rfl

/-- The `Q6SER` head launch spells the framed odd HEAD reader label. -/
theorem q6serLaunch_label (p : Bool) :
    Tile.Construction.Passes.Tdn.Core.q6serLaunch p =
      Tile.Construction.Prefix.Spelling.labelSpell (.north (.lo p .head 3)) := by
  cases p <;> rfl

/-- The first reader cell of the LU on its receiving face. -/
theorem readerTileL_lu_zm :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu zm =
      some (Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3) := rfl

theorem readerTileL_lu_xp :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu xp =
      some (Tile.Construction.Passes.Lift.Lift1J.LL.ln 0) := rfl

theorem readerTileL_lu_other (d : Direction 3) (h1 : d ≠ zm) (h2 : d ≠ xp) :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu d = none := by
  simp only [Tile.Construction.Passes.Lift.Lift1J.readerTileL]
  rw [if_neg h1, if_neg h2]

/-- **The first station entry**: the LU receives `lo … 3` on `zm`. -/
theorem lu_entry (j : Pass) (p b : Bool) (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (htile : en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu) :
    en.ind = zm ∧ Tile.Construction.Passes.Lift.Lift1J.inLab en =
        Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3 := by
  have hface := Tile.Construction.Passes.Lift.Lift1J.inFace_some
      ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).ent en hen).1
  rw [htile] at hface
  have hdir := (Tile.Construction.Passes.Tdn.StructJ.recv_in j p b
      (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b) en hen).2
  by_cases hz : en.ind = zm
  · refine ⟨hz, ?_⟩
    rw [hz, readerTileL_lu_zm] at hface
    exact (Option.some.inj hface).symm
  · exfalso
    have hxp : en.ind = xp := by
      by_contra hx
      rw [readerTileL_lu_other en.ind hz hx] at hface
      exact absurd hface (by simp)
    have hinl : Tile.Construction.Passes.Lift.Lift1J.inLab en =
        Tile.Construction.Passes.Lift.Lift1J.LL.ln 0 := by
      rw [hxp, readerTileL_lu_xp] at hface
      exact (Option.some.inj hface).symm
    rw [hinl, hxp] at hdir
    have hd : Tile.Construction.Passes.Tdn.StructJ.dirG
        (Tile.Construction.Passes.Tdn.StructJ.tag j p b (Tile.Construction.Passes.Lift.Lift1J.LL.ln
        0)) = xm := rfl
    rw [hd] at hdir
    exact absurd hdir (by decide)

section LaunchReceiver

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

end LaunchReceiver

section LaunchExtras

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

end LaunchExtras

section LaunchInstalled

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.State

open Tile.Construction.Labels.Inventory (Fam)

end LaunchInstalled

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

section Lo

end Lo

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

end NP

namespace LftWalk

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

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

end LftWalk

namespace Z10BWalk

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

end Z10BWalk

section LaunchAway

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.ProbeTailFSourceExclusion

open Tile.Construction.Family.ProbeTailFSourceTransport

open Tile.Construction.Family.F0TaggedCore

end LaunchAway

section LaunchReceiverFinal

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

end LaunchReceiverFinal

/-- **The `ConeLaw` clause of every route source**: either a route successor on its input,
or the next pass's first station (`lo … 3`), or the ordinary odd HEAD of the final hand-off.

The child is read off the checked block face grammar `Tile.Construction.Passes.Tdn.RouteJ.FaceR`;
the identifying theorem is the whole-star receiver `star_route`, with `star_lo3` /
`head_star_no_extra` at the launch stand-in.  The last pass at odd parity launches the even `Q6SER`
head reader; its whole-star receiver `even_head_launch_receiver` fixes the receiving face to `zm`
and returns the ordinary even HEAD. -/
theorem route_case (f : Fin 4) (j : Pass) (p : Bool) (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE)
    (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile j
        p en) ∈ starInventory.stock) :
    Case (.route f j p en hen hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = Tile.Construction.Travel.TrvStationOrient.rot f d :=
    ⟨(Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow f.val)).symm
        e, by
      change e = Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow f.val)
        ((Equiv.symm (Tile.Construction.Family.FrameAction.dirPerm
            (Tile.Construction.Native.QT.rhoPow f.val))) e)
      exact (Equiv.apply_symm_apply _ e).symm⟩
  by_cases hdi : d = en.ind
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ :=
    positive_faces (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p en)) u
      (Tile.Construction.Travel.TrvStationOrient.rot f d) hpos
  rw [frozen_face] at hX
  obtain ⟨a, ha, hLa⟩ := Option.map_eq_some_iff.mp hX
  rw [rot_opp, ← hLa] at hY
  have ha' : (en.t d).map (Tile.Construction.Passes.Tdn.RouteJ.spellT j p) = some a := ha
  rcases (Tile.Construction.Passes.Tdn.RouteJ.faces_all en
      (Tile.Construction.Passes.Tdn.RouteReceiving.actual_all en hen)).2 d with
    hnone | hdind | ⟨n, hn, hdir, hlab⟩
  · rw [hnone] at ha'
    cases ha'
  · exact absurd hdind hdi
  · have han : a = Tile.Construction.Passes.Tdn.RouteJ.spellT j p
      (Tile.Construction.Passes.Tdn.RouteJ.inLabR n) := by
      rw [hlab] at ha'
      exact (Option.some.inj ha').symm
    rw [hdir, Direction.opposite_opposite, han] at hY
    rcases (mem_allE_iff n).mp hn with hnA | hnL
    · -- an actual route successor on its input
      have htile := Tile.Construction.Passes.Tdn.RouteReceiving.star_route j p n hnA f u hu hY
      have hmemA : Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p n) ∈ starInventory.stock := by
        rw [← htile]
        exact hu
      refine Or.inr (Or.inl ⟨.route f j p n hnA hmemA, ?_, ?_⟩)
      · show Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile
          j p n) = u
        exact htile.symm
      · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
          Tile.Construction.Travel.TrvStationOrient.rot f n.ind
        rw [rot_opp, hdir, Direction.opposite_opposite]
    · -- the launch stand-in: the pass hand-off or the final HEAD hand-off
      have hind : n.ind = zm := by rw [hnL]; rfl
      have hinl : Tile.Construction.Passes.Tdn.RouteJ.inLabR n =
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch := by rw [hnL]; rfl
      rw [hind, rot_zm, hinl, launch_label] at hY
      by_cases hj : j.val < 11
      · -- passes 1-11: the next pass's first station receives `lo … 3` on `zm`
        rw [Tile.Construction.Passes.Tdn.Core.nextLaunch, dif_pos hj] at hY
        obtain ⟨enLU, hheadLU, -, htileLU⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN (!p)
            false).head
        have henLU : enLU ∈ Tile.Construction.Passes.Tdn.StructJ.entsN (!p) false :=
            List.mem_of_mem_head? hheadLU
        obtain ⟨hindLU, hinLabLU⟩ := lu_entry j (!p) false enLU henLU htileLU
        have hstr : Tile.Construction.Passes.Tdn.StationOrient.strTile (⟨j.val + 1, (by clear * - hj; omega)⟩) (!p)
            false enLU =
            Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 (⟨j.val + 1, (by clear * - hj; omega)⟩) (!p) := by
          refine Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.station_of_incoming_lo3
            (⟨j.val + 1, (by clear * - hj; omega)⟩) (!p) false enLU henLU ?_
          rw [hinLabLU]
          rfl
        have hu' : u = Tile.Construction.Frames.Frozen.tile f
            (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 (⟨j.val + 1, (by clear * - hj; omega)⟩) (!p)) :=
          Tile.Construction.Passes.Tdn.RouteReceiving.star_lo3 (⟨j.val + 1, (by clear * - hj; omega)⟩) (!p) f u hu
              hY
        have hmemLU : Tile.Construction.Frames.Frozen.tile f
            (Tile.Construction.Passes.Tdn.StationOrient.strTile (⟨j.val + 1, (by clear * - hj; omega)⟩) (!p) false
                enLU) ∈
              starInventory.stock := by
          rw [hstr, ← hu']
          exact hu
        refine Or.inr (Or.inl ⟨.station f (⟨j.val + 1, (by clear * - hj; omega)⟩) (!p) false enLU henLU hmemLU,
          ?_, ?_⟩)
        · show Tile.Construction.Frames.Frozen.tile f
            (Tile.Construction.Passes.Tdn.StationOrient.strTile (⟨j.val + 1, (by clear * - hj; omega)⟩) (!p) false
                enLU) = u
          rw [hstr]
          exact hu'.symm
        · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
            Tile.Construction.Travel.TrvStationOrient.rot f enLU.ind
          rw [rot_opp, hdir, Direction.opposite_opposite, hind, hindLU]
      · -- the final pass: parity `e` hands off to the ordinary odd HEAD, parity `o` to the
        -- ordinary even HEAD (row-25 receiver `even_head_launch_receiver`)
        rw [Tile.Construction.Passes.Tdn.Core.nextLaunch, dif_neg hj] at hY
        by_cases hp : p = false
        · rw [show (!p) = true by rw [hp]; rfl] at hY
          have hlabel : Tile.Construction.Frames.Frozen.label f
              (Tile.Construction.Passes.Tdn.Core.q6serLaunch true) =
              Tile.Construction.Family.F0TaggedCore.render
                  (Tile.Construction.Prefix.NativeSpell.loHead, f) := by
            rw [q6serLaunch_label true]
            exact Tile.Construction.Seed.HeadTransfer.head_label_eq f
          have hu' : u = Tile.Construction.Prefix.NativeSpell.readerTile f := by
            refine Tile.Construction.Seed.HeadTransfer.head_star_no_extra f u hu ?_
            rw [← hlabel]
            exact hY
          refine Or.inr (Or.inr ⟨(true, f), ?_, ?_⟩)
          · rw [hu', Tile.Construction.Orientation.ResidueGate.readerTile_eq f]
            rfl
          · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
              Tile.Construction.Orientation.Head.input (true, f)
            rw [Tile.Construction.Orientation.Head.input, rot_opp, hdir,
                Direction.opposite_opposite, hind, rot_zm]
        · -- the final odd pass hands off to the ordinary even HEAD
          have hpt : p = true := by
            clear * - hp
            revert hp
            cases p <;> simp
          rw [show (!p) = false by rw [hpt]; rfl] at hY
          have hface : u zm = some (Tile.Construction.Frames.Frozen.label f launchQ) := hY
          have hu' : u = Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ordinaryHead false
              f :=
            even_head_launch_receiver f u hu hface
          refine Or.inr (Or.inr ⟨(false, f), ?_, ?_⟩)
          · show Tile.Construction.Orientation.Head.tileRaw (false, f) = u
            rw [hu']
            rfl
          · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
              Tile.Construction.Orientation.Head.input (false, f)
            rw [Tile.Construction.Orientation.Head.input, rot_opp, hdir,
              Direction.opposite_opposite, hind, rot_zm]

/-- A non-private label's tag is canonical (the tag normalises the LO level bit). -/
theorem tag_canon_nonpriv {j : Pass} {p b : Bool} {l : Tile.Construction.Passes.Lift.Lift1J.LL}
    (h : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false) :
    Tile.Construction.Probe.SpellFaithful3.CanonN (Tile.Construction.Passes.Tdn.StructJ.tag j p b
        l) = true := by
  cases l <;> simp_all [Tile.Construction.Passes.Lift.Lift1J.isPriv,
      Tile.Construction.Passes.Tdn.StructJ.tag, Tile.Construction.Probe.SpellFaithful3.CanonN,
    Tile.Construction.Passes.Lift.Lift1J.isCur]

theorem isPriv_key (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
    Tile.Construction.Passes.Lift.Lift1J.isPriv (key l) =
    Tile.Construction.Passes.Lift.Lift1J.isPriv l := by
  cases l <;> rfl

theorem spellN_key {j : Pass} {p b : Bool} (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
    Tile.Construction.Passes.Tdn.StructJ.spellN j p b (key l) =
        Tile.Construction.Passes.Tdn.StructJ.spellN j p b l := by
  cases l <;> rfl

/-- A non-private station label is spelled without the bit. -/
theorem spellN_bit {j : Pass} {p : Bool} {b b' : Bool} {l : Tile.Construction.Passes.Lift.Lift1J.LL}
    (h : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false) :
    Tile.Construction.Passes.Tdn.StructJ.spellN j p b' l =
        Tile.Construction.Passes.Tdn.StructJ.spellN j p b l := by
  match l with
  | .guide g => cases g <;> rfl
  | .lo nxt n => rfl
  | .ln e => rfl
  | .bi => rfl
  | .cp => rfl
  | .branch v => rfl
  | .q v => rfl
  | .d v => rfl
  | .sa v => rfl
  | .reset => rfl
  | .store e => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at h
  | .northPath k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at h
  | .evenJog e => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at h
  | .evenDrop e => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at h
  | .oddRepair k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at h
  | .returnPath k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at h
  | .bridge k o => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at h
  | .shear l k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at h
  | .missing => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at h

theorem present_spec {p : Bool} {l : Tile.Construction.Passes.Lift.Lift1J.LL}
    (h : present p l = true) :
    ∃ (b' : Bool) (n : Tile.Construction.Passes.Lift.Lift1J.Ent), n ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b' ∧
      key (Tile.Construction.Passes.Lift.Lift1J.inLab n) = key l := by
  unfold present at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨n, hn, hb⟩ := List.any_eq_true.mp h
    exact ⟨false, n, hn, by simpa using hb⟩
  · obtain ⟨n, hn, hb⟩ := List.any_eq_true.mp h
    exact ⟨true, n, hn, by simpa using hb⟩

theorem stationFacesOK_true (p b : Bool) : stationFacesOK p b = true := by
  cases p <;> cases b <;> decide +kernel

/-- Strip the face prefix of the search: a non-private, non-input, non-guide, non-reset label
is present. -/
theorem present_of_face {p : Bool} {l : Tile.Construction.Passes.Lift.Lift1J.LL} {d : Direction 3}
    {ind : Direction 3}
    (h : (Tile.Construction.Passes.Lift.Lift1J.isPriv l || decide (d = ind) ||
            (match l with
              | .guide _ => true
              | .reset => true
              | .lo _ n => decide (n ≤ 3) && present p l
              | l => present p l)) = true)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false) (hd : d ≠ ind)
        (hg : isGuide l = false)
    (hr : l ≠ Tile.Construction.Passes.Lift.Lift1J.LL.reset) : present p l = true := by
  rw [hp, Bool.false_or, show decide (d = ind) = false from by simp [hd],
    Bool.false_or] at h
  match l with
  | .guide g => simp [isGuide] at hg
  | .reset => exact absurd rfl hr
  | .lo nxt n =>
      rw [Bool.and_eq_true] at h
      exact h.2
  | .ln e => simpa using h
  | .bi => simpa using h
  | .cp => simpa using h
  | .branch v => simpa using h
  | .q v => simpa using h
  | .d v => simpa using h
  | .sa v => simpa using h
  | .store e => simpa using h
  | .northPath k => simpa using h
  | .evenJog e => simpa using h
  | .evenDrop e => simpa using h
  | .oddRepair k => simpa using h
  | .returnPath k => simpa using h
  | .bridge k o => simpa using h
  | .shear l k => simpa using h
  | .missing => simpa using h

/-- **The mechanical formula entries**: a non-private, non-guide, non-reset face label of a
station entry is the spelled receiving label of an entry of one of the two bit-shapes. -/
theorem entry_mech (j : Pass) (p b : Bool) (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1J.LL) (ht : en.t d = some l)
        (hd : d ≠ en.ind)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false) (hg : isGuide l = false)
        (hr : l ≠ Tile.Construction.Passes.Lift.Lift1J.LL.reset) :
    ∃ (b' : Bool) (n : Tile.Construction.Passes.Lift.Lift1J.Ent), n ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b' ∧
      key (Tile.Construction.Passes.Lift.Lift1J.inLab n) = key l ∧
      Tile.Construction.Passes.Tdn.StructJ.spellN j p b'
          (Tile.Construction.Passes.Lift.Lift1J.inLab n) =
          Tile.Construction.Passes.Tdn.StructJ.spellN j p b l := by
  have h := List.all_eq_true.mp (stationFacesOK_true p b) en hen
  have h2 := List.all_eq_true.mp h d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
  rw [ht] at h2
  dsimp only at h2
  have hpres : present p l = true := present_of_face h2 hp hd hg hr
  obtain ⟨b', n, hn, hkey⟩ := present_spec hpres
  refine ⟨b', n, hn, hkey, ?_⟩
  rw [← spellN_key (j := j) (p := p) (b := b') (Tile.Construction.Passes.Lift.Lift1J.inLab n), hkey,
    spellN_key (j := j) (p := p) (b := b') l, spellN_bit (b' := b') hp]

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

/-- The receiving face of an entry is the formula face of its label. -/
theorem entry_ind (j : Pass) (p b : Bool) (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv (Tile.Construction.Passes.Lift.Lift1J.inLab
        en) = false) :
    en.ind = Tile.Construction.Passes.Lift.Lift1J.dirF
        (Tile.Construction.Passes.Lift.Lift1J.inLab en) := by
  rw [← (Tile.Construction.Passes.Tdn.StructJ.recv_in j p b
      (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b) en hen).2,
    Tile.Construction.Passes.Tdn.StructJ.dirG_tag_nonpriv j p b _ hp]

theorem dirF_key (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
    Tile.Construction.Passes.Lift.Lift1J.dirF (key l) =
    Tile.Construction.Passes.Lift.Lift1J.dirF l := by
  cases l <;> rfl

theorem isPriv_of_key_eq {a b : Tile.Construction.Passes.Lift.Lift1J.LL} (h : key a = key b) :
    Tile.Construction.Passes.Lift.Lift1J.isPriv a = Tile.Construction.Passes.Lift.Lift1J.isPriv
        b := by
  rw [← isPriv_key a, ← isPriv_key b, h]

/-- The `lo … 3` spelling forces level 3. -/
theorem spellN_eq_lo3 {j : Pass} {p b : Bool} {l : Tile.Construction.Passes.Lift.Lift1J.LL}
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false)
    (h : Tile.Construction.Passes.Tdn.StructJ.spellN j p b l =
        Tile.Construction.Passes.Tdn.Core.lo j p 3) :
    ∃ nxt, l = Tile.Construction.Passes.Lift.Lift1J.LL.lo nxt 3 := by
  have htag : Tile.Construction.Passes.Tdn.StructJ.tag j p b l =
      Tile.Construction.Passes.Tdn.StructJ.GLab.rdr j p (.lo false 3) := by
    have hsp : Tile.Construction.Passes.Tdn.StructJ.spellG
        (Tile.Construction.Passes.Tdn.StructJ.tag j p b l) =
        Tile.Construction.Passes.Tdn.StructJ.spellG (Tile.Construction.Passes.Tdn.StructJ.tag j p b
            (Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3)) := by
      rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag j p b l,
        Tile.Construction.Passes.Tdn.StructJ.spellG_tag j p b
            (Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3), h]
      rfl
    exact Tile.Construction.Probe.SpellFaithful3.spellN_inj _ _ (tag_canon_nonpriv hp) rfl hsp
  match l with
  | .lo nxt n =>
      refine ⟨nxt, ?_⟩
      have h' := htag
      simp only [Tile.Construction.Passes.Tdn.StructJ.tag] at h'
      injection h' with _ _ h2
      injection h2 with _ h3
      rw [h3]
  | .ln e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .bi => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .cp => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .branch v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .q v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .d v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .sa v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .store e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .northPath k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .evenJog e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .evenDrop e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .oddRepair k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .returnPath k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .bridge k o => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .guide g => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .reset => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .shear l k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .missing => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag

/-- **The route tail entry**: the first tail tile receives `.resetStart` on `ym`. -/
theorem reset_entry :
    ∃ n ∈ Tile.Construction.Passes.Tdn.RouteJ.eT, n.ind = Tile.Checker.TreeStock.ym ∧
      Tile.Construction.Passes.Tdn.RouteJ.inLabR n =
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.resetStart := by
  have h : (Tile.Construction.Passes.Tdn.RouteJ.eT.any resetCk) = true := by decide +kernel
  obtain ⟨n, hn, hb⟩ := List.any_eq_true.mp h
  simp only [resetCk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact ⟨n, hn, hb.1, hb.2⟩

/-- The station entry of a non-private, internal receiving label is the partner, on its input. -/
theorem station_child_src {j : Pass} {p b : Bool} {f : Fin 4}
    (n : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hn : n ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hint : Tile.Construction.Passes.Tdn.StructJ.spellN j p b
        (Tile.Construction.Passes.Lift.Lift1J.inLab n) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hface : u (Tile.Construction.Travel.TrvStationOrient.rot f n.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b (Tile.Construction.Passes.Lift.Lift1J.inLab n))))
    {d : Direction 3}
    (hd' : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        Tile.Construction.Travel.TrvStationOrient.rot f n.ind) :
    ∃ s' : Src, tileRaw s' = u ∧ (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        input s' := by
  have hu' := Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.star_station_internal
      j p b n hn hint
    f u hu hface
  have hmem' : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Tdn.StationOrient.strTile j p b n) ∈
      starInventory.stock := by
    rw [← hu']; exact hu
  refine ⟨.station f j p b n hn hmem', hu'.symm, ?_⟩
  show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f n.ind
  exact hd'

/-- **The mechanical non-private child**: the receiving entry named by `entry_mech` receives the
label, so `star_station_internal` identifies the partner as that station, on its input. -/
theorem station_mech_child (j : Pass) (p b : Bool) (f : Fin 4)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b) (d : Direction 3)
        (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hl : en.t d = some l) (hdi : d ≠ en.ind) (hdn : d =
        (Tile.Construction.Passes.Lift.Lift1J.dirF l).opposite)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false) (hg : isGuide l = false)
        (hr : l ≠ Tile.Construction.Passes.Lift.Lift1J.LL.reset)
    (hnf : ¬ ∃ nxt, l = Tile.Construction.Passes.Lift.Lift1J.LL.lo nxt 3)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b l))) :
    ∃ s' : Src, tileRaw s' = u ∧ (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        input s' := by
  obtain ⟨hb, n, hn, hkey, hspell⟩ := entry_mech j p b en hen d l hl hdi hp hg hr
  have hint : Tile.Construction.Passes.Tdn.StructJ.spellN j p hb
      (Tile.Construction.Passes.Lift.Lift1J.inLab n) ≠ Tile.Construction.Passes.Tdn.Core.lo j p
      3 := by
    intro h
    exact hnf (spellN_eq_lo3 hp (hspell.symm.trans h))
  have hnp : Tile.Construction.Passes.Lift.Lift1J.isPriv
      (Tile.Construction.Passes.Lift.Lift1J.inLab n) = false := by
    rw [isPriv_of_key_eq hkey, hp]
  have hnd : n.ind = Tile.Construction.Passes.Lift.Lift1J.dirF
      (Tile.Construction.Passes.Lift.Lift1J.inLab n) := entry_ind j p hb n hn hnp
  have hdir : Tile.Construction.Passes.Lift.Lift1J.dirF
      (Tile.Construction.Passes.Lift.Lift1J.inLab n) = Tile.Construction.Passes.Lift.Lift1J.dirF
      l := by
    rw [← dirF_key (Tile.Construction.Passes.Lift.Lift1J.inLab n), ← dirF_key l, hkey]
  have hd' : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f n.ind := by
    rw [rot_opp, hdn, Direction.opposite_opposite, ← hdir, ← hnd]
  have hface : u (Tile.Construction.Travel.TrvStationOrient.rot f n.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          hb (Tile.Construction.Passes.Lift.Lift1J.inLab n))) := by
    rw [← hd', hspell]
    exact hY
  exact station_child_src n hn hint hu hface hd'

/-- **The `lo … 3` child**: the launch `lo … 3` is received by the pass's first station (the LU),
identified by `star_lo3` on the fixed `zm` face. -/
theorem station_lu_child (j : Pass) (p b : Bool) (f : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) (hdn : d =
        (Tile.Construction.Passes.Lift.Lift1J.dirF l).opposite)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false)
    (hlo3 : Tile.Construction.Passes.Tdn.StructJ.spellN j p b l =
        Tile.Construction.Passes.Tdn.Core.lo j p 3)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b l))) :
    ∃ s' : Src, tileRaw s' = u ∧ (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        input s' := by
  obtain ⟨enLU, hheadLU, -, htileLU⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p
      false).head
  have henLU : enLU ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p false :=
      List.mem_of_mem_head? hheadLU
  obtain ⟨hindLU, hinLabLU⟩ := lu_entry j p false enLU henLU htileLU
  obtain ⟨nxt, hnlo⟩ := spellN_eq_lo3 hp hlo3
  have hdir : Tile.Construction.Passes.Lift.Lift1J.dirF l = Tile.Checker.TreeStock.zm := by
    rw [hnlo]
    rfl
  have hzm : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Checker.TreeStock.zm := by
    rw [rot_opp, hdn, Direction.opposite_opposite, hdir, rot_zm]
  have hface : u Tile.Checker.TreeStock.zm =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.lo j p
          3)) := by
    rw [← hzm, ← hlo3]
    exact hY
  have hu' := Tile.Construction.Passes.Tdn.RouteReceiving.star_lo3 j p f u hu hface
  have hstr : Tile.Construction.Passes.Tdn.StationOrient.strTile j p false enLU =
      Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 j p :=
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.station_of_incoming_lo3 j p
        false enLU henLU
      (by rw [hinLabLU]; rfl)
  have hmemLU : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Tdn.StationOrient.strTile j p false enLU) ∈
      starInventory.stock := by
    rw [hstr, ← hu']
    exact hu
  have hd' : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f enLU.ind := by
    rw [hzm, hindLU, rot_zm]
  refine ⟨.station f j p false enLU henLU hmemLU, ?_, ?_⟩
  · show Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile
      j p false enLU) = u
    rw [hstr]
    exact hu'.symm
  · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f enLU.ind
    exact hd'

/-- **The `.reset` child**: the station fork's reset label is the route tail's input, identified by
`star_route`. -/
theorem station_reset_child (j : Pass) (p b : Bool) (f : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) (hdn : d =
        (Tile.Construction.Passes.Lift.Lift1J.dirF l).opposite)
    (hl : l = Tile.Construction.Passes.Lift.Lift1J.LL.reset)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b l))) :
    ∃ s' : Src, tileRaw s' = u ∧ (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        input s' := by
  obtain ⟨n, hn, hind, hinlab⟩ := reset_entry
  have hnA : n ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE :=
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hn)))
  have hdir : Tile.Construction.Passes.Lift.Lift1J.dirF l = Tile.Checker.TreeStock.ym := by
    rw [hl]
    rfl
  have hsp : Tile.Construction.Passes.Tdn.RouteJ.spellT j p
      (Tile.Construction.Passes.Tdn.RouteJ.inLabR n) =
      Tile.Construction.Passes.Tdn.StructJ.spellN j p b l := by
    rw [hinlab, hl]
    rfl
  have hd' : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f n.ind := by
    rw [rot_opp, hdn, Direction.opposite_opposite, hdir, hind]
  have hface : u (Tile.Construction.Travel.TrvStationOrient.rot f n.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR n))) := by
    rw [← hd', hsp]
    exact hY
  have hu' := Tile.Construction.Passes.Tdn.RouteReceiving.star_route j p n hnA f u hu hface
  have hmemR : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p n) ∈ starInventory.stock := by
    rw [← hu']; exact hu
  refine ⟨.route f j p n hnA hmemR, hu'.symm, ?_⟩
  show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f n.ind
  exact hd'

/-- **The `ConeLaw` clause of every station source.** -/
theorem station_case (f : Fin 4) (j : Pass) (p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hmem :
        Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile j
        p b en) ∈ starInventory.stock) :
    Case (.station f j p b en hen hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = Tile.Construction.Travel.TrvStationOrient.rot f d :=
    ⟨(Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow f.val)).symm
        e, by
      change e = Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow f.val)
        ((Equiv.symm (Tile.Construction.Family.FrameAction.dirPerm
            (Tile.Construction.Native.QT.rhoPow f.val))) e)
      exact (Equiv.apply_symm_apply _ e).symm⟩
  by_cases hdi : d = en.ind
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ :=
    positive_faces (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Passes.Tdn.StationOrient.strTile j p b en)) u
      (Tile.Construction.Travel.TrvStationOrient.rot f d) hpos
  rw [frozen_face] at hX
  obtain ⟨a, ha, hLa⟩ := Option.map_eq_some_iff.mp hX
  rw [← hLa] at hY
  have ha' : (en.t d).map (Tile.Construction.Passes.Tdn.StructJ.spellN j p b) = some a := ha
  rcases ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).ent en hen).2 d with
      hnone | hind | ⟨l, hl, hcase⟩
  · rw [hnone] at ha'
    cases ha'
  · exact absurd hind hdi
  · have han : a = Tile.Construction.Passes.Tdn.StructJ.spellN j p b l := by
      rw [hl] at ha'
      exact (Option.some.inj ha').symm
    rw [han] at hY
    rcases hcase with ⟨hpv, n, hn, hdn, hln⟩ | ⟨hp, hdn⟩
    · -- a private successor label: the next entry of the same station
      have hface : u (Tile.Construction.Travel.TrvStationOrient.rot f n.ind) =
          some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN
              j p b (Tile.Construction.Passes.Lift.Lift1J.inLab n))) := by
        have hd' : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
            Tile.Construction.Travel.TrvStationOrient.rot f n.ind := by
          rw [rot_opp, hdn, Direction.opposite_opposite]
        rw [← hd', ← hln]
        exact hY
      have hint : Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab n) ≠ Tile.Construction.Passes.Tdn.Core.lo j p
          3 :=
        priv_spell_ne_lo3 n hn (by rw [← hln]; exact hpv)
      have hd' : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
          Tile.Construction.Travel.TrvStationOrient.rot f n.ind := by
        rw [rot_opp, hdn, Direction.opposite_opposite]
      exact Or.inr (Or.inl (station_child_src n hn hint hu hface hd'))
    · -- a non-private label: the receiving formula entry
      match l with
      | .lo nxt m =>
          by_cases hm3 : m = 3
          · have hlo3 : Tile.Construction.Passes.Tdn.StructJ.spellN j p b
              (Tile.Construction.Passes.Lift.Lift1J.LL.lo nxt m) =
                Tile.Construction.Passes.Tdn.Core.lo j p 3 := by rw [hm3]; rfl
            exact Or.inr (Or.inl (station_lu_child j p b f d _ hdn hp hlo3 hu hY))
          · have hnf : ¬ ∃ nxt', Tile.Construction.Passes.Lift.Lift1J.LL.lo nxt m =
              Tile.Construction.Passes.Lift.Lift1J.LL.lo nxt' 3 := by
              rintro ⟨nxt', h⟩
              injection h with _ h2
              exact hm3 h2
            exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
              (by intro h; cases h) hnf hu hY))
      | .guide g => exact Or.inr (Or.inl (station_guide_child j p b f d _ hdn hp g rfl hu hY))
      | .reset => exact Or.inr (Or.inl (station_reset_child j p b f d _ hdn rfl hu hY))
      | .ln e => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .bi => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .cp => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .branch v => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .q v => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .d v => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .sa v => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .store e => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .northPath k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .evenJog e => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .evenDrop e => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .oddRepair k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .returnPath k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .bridge k o => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .shear l k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .missing => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp

/-- **Every source of the block satisfies its cone clause.** -/
theorem case : ∀ s : Src, Case s
  | .station f j p b en hen hmem => station_case f j p b en hen hmem
  | .route f j p en hen hmem => route_case f j p en hen hmem

end Tile.Construction.Orientation.Tdn



end

-- source: Tile.Construction.Orientation.OrientationCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- **TDN closes.**  Its three alternatives are the input, a TDN source and an ordinary
HEAD source. -/
theorem tdn_case_proof (s : Tile.Construction.Orientation.Tdn.Src) : SumCase (.tdn s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Tdn.case s u e hu hpos with h | ⟨s', ht, hi⟩ | ⟨hh, ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.tdn s', ht, hi⟩
  · exact Or.inr ⟨.head hh, ht, hi⟩

end Tile.Construction.Orientation.OrientationCertificate



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.OrientationCertificate in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ (s : Tile.Construction.Orientation.Tdn.Src),
    SumCase (.tdn s) :=
  @Tile.Construction.Orientation.OrientationCertificate.tdn_case_proof
end
