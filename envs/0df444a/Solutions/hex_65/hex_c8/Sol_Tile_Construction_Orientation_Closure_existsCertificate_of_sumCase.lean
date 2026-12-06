-- Prove2me | solution 1 for Tile.Construction.Orientation.Closure.existsCertificate_of_sumCase
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T11:31:45.775003+00:00
-- url     : https://prove2.me/submissions/a17e5929-526d-4c4f-a56e-a61d716e1e02

import Definitions.hex_a4.hex_e6.Def_Tile_Construction_Orientation_Closure_part2
import Definitions.hex_f9.hex_83.Def_Tile_Construction_Prefix_PrefixeTypedEven
import Theorems.hex_fa.hex_61.Thm_Tile_Construction_Orientation_Prefixe_segment_input_nonblank
import Theorems.hex_42.hex_db.Thm_Tile_Construction_Orientation_OrientationCertificate_hin
import Definitions.hex_6a.hex_78.Def_Tile_Construction_Native_SeedGate_grp
import Theorems.hex_75.hex_2f.Thm_Tile_Construction_Prefix_NativeSpell_readerFibreCensus_of
import Theorems.hex_29.hex_fb.Thm_Tile_Construction_Orientation_Oddsel_hinOK
import Theorems.hex_05.hex_fc.Thm_Tile_Construction_Orientation_OrientationCertificate_hinOK
import Theorems.hex_10.hex_37.Thm_Tile_Construction_Orientation_Trv_hinOK
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.MetricSpace.Antilipschitz
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Char.Basic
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.String.Basic
import Mathlib.Tactic
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean
import Init.Data.Option.Basic
import Lean.Elab.Tactic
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
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Ord.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Result
import Mathlib.Data.Finset.Range
import Mathlib.Data.Multiset.Range
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sets
import Std.Data.String.ToNat
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Rat.Basic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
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
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.ExistsUnique
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Pi
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Option.NAry
import Mathlib.Logic.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Lex
import Mathlib.Order.RelClasses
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
import Mathlib.Tactic.SplitIfs
import Init.Control.StateRef
import Init.Data.Ord.UInt
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.ST
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.TreeMap.Basic
import Init.Coe
import Init.Control.Reader
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.System.IOError
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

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

-- source: Tile.Geometry.QuarterTurn
section

namespace Tile

namespace Geometry

namespace QuarterTurn

@[simp]
theorem rotatePosition_zero (p : Position 3) :
    rotatePosition .zero p = p := by
  ext i
  fin_cases i <;> rfl

end QuarterTurn

end Geometry

end Tile



end

-- source: Tile.Checker.FiniteSeedCertificate
section

namespace Tile

namespace Checker

namespace FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Manifest

omit [DecidableEq Label] in
/-- A member of a coordinate-injective manifest is materialized at its named
position with its exact tile value. -/
theorem raw_apply_of_mem_of_position_nodup
    {manifest : Manifest d Label} {cell : SeedCell d Label}
    (hcell : cell ∈ manifest)
    (hnodup : (manifest.map SeedCell.position).Nodup) :
    manifest.raw cell.position = some cell.tile := by
  induction manifest with
  | nil => simp at hcell
  | cons head tail ih =>
      simp only [List.mem_cons] at hcell
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rw [raw]
      rcases hcell with rfl | htail
      · exact Configuration.place_same _ _ _
      · have hne : cell.position ≠ head.position := by
          intro equality
          apply hnodup.1
          rw [← equality]
          exact List.mem_map_of_mem htail
        rw [Configuration.place_of_ne _ _ hne]
        exact ih htail hnodup.2

omit [DecidableEq Label] in
/-- A coordinate absent from a manifest's position list remains vacant in its
materialized raw assembly. -/
theorem raw_apply_none_of_not_mem_position
    (manifest : Manifest d Label) (position : Geometry.Position d)
    (hposition : position ∉ manifest.map SeedCell.position) :
    manifest.raw position = none := by
  induction manifest with
  | nil => simp [raw, Configuration.empty]
  | cons head tail ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hposition
      rw [raw, Configuration.place_of_ne _ _ hposition.1]
      exact ih hposition.2

end Manifest

end FiniteSeed

end Checker

end Tile



end

-- source: Tile.Construction.Seed.Columns
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

theorem dirIndex_dirOf {k : ℕ} (hk : k < 6) : dirIndex (dirOf k) = k := by
  interval_cases k <;> rfl

theorem step_dirOf {k : ℕ} (hk : k < 6) : (dirOf k).step = pos (dx k) (dy k) (dz k) := by
  interval_cases k <;> funext a <;> fin_cases a <;> rfl

theorem pos_eq_iff {a b c a' b' c' : ℤ} :
    pos a b c = pos a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0, by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem cellPos_eq_iff {o : Position 3} {i j : ℕ} {e e' : Entry} :
    cellPos o i e = cellPos o j e' ↔
      32 * (i : ℤ) + e.x = 32 * (j : ℤ) + e'.x ∧ e.y = e'.y ∧ e.z = e'.z := by
  unfold cellPos
  rw [add_right_inj, pos_eq_iff]

theorem mem_seedManifest {T : Templates} {o : Position 3} {w : List Bool}
    {c : SeedCell 3 Label} :
    c ∈ seedManifest T o w ↔ ∃ i < w.length, ∃ e ∈ colTemplate T w i, c = colCell o i e := by
  simp only [seedManifest, column, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩

theorem allBool_iff (p : Bool → Bool) : allBool p = true ↔ ∀ b, p b = true := by
  constructor
  · intro h b
    simp only [allBool, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    cases b
    · exact h.1
    · exact h.2
  · intro h
    simp [allBool, h]

section Checks

variable {T : Templates} (hT : checksB T = true)

include hT

theorem checks_template (b f l : Bool) : templateB T b f l = true := by
  have h := (Bool.and_eq_true_iff.mp hT).1
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h b) f) l

theorem checks_adj (b f b' l' : Bool) : adjB (T b f false) (T b' false l') = true := by
  have h := (Bool.and_eq_true_iff.mp hT).2
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp
    ((allBool_iff _).mp h b) f) b') l'

theorem checks_nodup (b f l : Bool) : nodupB (T b f l) = true := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem checks_hi (b f l : Bool) : ∀ e ∈ T b f l, e.x ≤ 32 := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem checks_lo (b l : Bool) : ∀ e ∈ T b false l, -1 ≤ e.x := by
  have h := checks_template hT b false l
  simp only [templateB, Bool.and_eq_true, Bool.false_or, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h.1.1.2

end Checks

theorem linkB_iff {e e' : Entry} {k : ℕ} {s : ℤ} :
    linkB e e' k s = true ↔
      k < 6 ∧ e'.x = e.x + dx k + s ∧ e'.y = e.y + dy k ∧ e'.z = e.z + dz k ∧
        e.code k ≠ 0 ∧ e.code k = e'.code (opp k) := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
  tauto

theorem sameCoord_false {e e' : Entry} (h : (!sameCoord e e') = true) :
    ¬(e.x = e'.x ∧ e.y = e'.y ∧ e.z = e'.z) := by
  rintro ⟨hx, hy, hz⟩
  simp [sameCoord, hx, hy, hz] at h

theorem nodupB_map (o : Position 3) (i : ℕ) :
    ∀ l : List Entry, nodupB l = true → (l.map (cellPos o i)).Nodup
  | [], _ => List.nodup_nil
  | e :: rest, h => by
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true] at h
      refine List.nodup_cons.mpr ⟨?_, nodupB_map o i rest h.2⟩
      intro hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
      exact sameCoord_false (h.1 e' he') ⟨by omega, hy.symm, hz.symm⟩

section Separation

variable {T : Templates} (hT : checksB T = true) (o : Position 3)

include hT

theorem colTemplate_hi (w : List Bool) (i : ℕ) : ∀ e ∈ colTemplate T w i, e.x ≤ 32 :=
  checks_hi hT _ _ _

theorem colTemplate_lo (w : List Bool) {i : ℕ} (hi : i ≠ 0) :
    ∀ e ∈ colTemplate T w i, -1 ≤ e.x := by
  have h0 : (i == 0) = false := by simpa using hi
  unfold colTemplate
  rw [h0]
  exact checks_lo hT _ _

/-- Columns `i < j` share no cell. -/
theorem columns_disjoint (w : List Bool) {i j : ℕ} (hij : i < j) (hj : j < w.length)
    {e e' : Entry} (he : e ∈ colTemplate T w i) (he' : e' ∈ colTemplate T w j) :
    cellPos o i e ≠ cellPos o j e' := by
  intro heq
  obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
  have hhi := colTemplate_hi hT w i e he
  have hlo := colTemplate_lo hT w (by omega : j ≠ 0) e' he'
  have hj1 : j = i + 1 := by omega
  subst hj1
  have hlast : (i + 1 == w.length) = false := by simpa using (by omega : i + 1 ≠ w.length)
  have hfirst : (i + 1 == 0) = false := by simp
  unfold colTemplate at he he'
  rw [hlast] at he
  rw [hfirst] at he'
  have hadj := checks_adj hT (w.getD i false) (i == 0) (w.getD (i + 1) false)
    (i + 1 + 1 == w.length)
  simp only [adjB, List.all_eq_true, List.mem_filter, decide_eq_true_eq] at hadj
  have hx' : e.x = e'.x + 32 := by push_cast at hx; omega
  have := hadj e ⟨he, by omega⟩ e' ⟨he', by omega⟩
  simp [hx', hy, hz] at this

/-- **Distinct positions.** For every word the manifest names every position
at most once. -/
theorem seedManifest_position_nodup (w : List Bool) :
    ((seedManifest T o w).map SeedCell.position).Nodup := by
  have hmap : (seedManifest T o w).map SeedCell.position =
      (List.range w.length).flatMap fun i => (colTemplate T w i).map (cellPos o i) := by
    simp only [seedManifest, column, List.map_flatMap, List.map_map]
    rfl
  rw [hmap, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · unfold colTemplate
    exact nodupB_map o i _ (checks_nodup hT _ _ _)
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := w.length))
    intro i j hi hj hij
    simp only [Function.onFun]
    intro p hp hp'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨e', he', heq⟩ := List.mem_map.mp hp'
    exact columns_disjoint hT o w hij (List.mem_range.mp hj) he he' heq.symm

theorem raw_cellPos (w : List Bool) {i : ℕ} (hi : i < w.length) {e : Entry}
    (he : e ∈ colTemplate T w i) :
    (seedManifest T o w).raw (cellPos o i e) = some e.tile :=
  Manifest.raw_apply_of_mem_of_position_nodup (cell := colCell o i e)
    (mem_seedManifest.mpr ⟨i, hi, e, he, rfl⟩) (seedManifest_position_nodup hT o w)

end Separation

section Reach

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

omit hT in
theorem support_cell {p : Position 3} (hp : p ∈ (seedManifest T o w).raw.support) :
    ∃ i < w.length, ∃ e ∈ colTemplate T w i, p = cellPos o i e := by
  rw [Manifest.support_raw] at hp
  simp only [Manifest.supportFinset, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hp
  obtain ⟨c, hc, rfl⟩ := hp
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  exact ⟨i, hi, e, he, rfl⟩

end Reach

theorem atB_iff {e : Entry} {x y z : ℤ} : atB e x y z = true ↔ e.x = x ∧ e.y = y ∧ e.z = z := by
  simp only [atB, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem cellPos_eq_pos_iff {o : Position 3} {i : ℕ} {e : Entry} {a b c : ℤ} :
    cellPos o i e = o + pos a b c ↔ 32 * (i : ℤ) + e.x = a ∧ e.y = b ∧ e.z = c := by
  unfold cellPos
  rw [add_right_inj, pos_eq_iff]

theorem dirOf_dirIndex (q : Direction 3) : dirOf (dirIndex q) = q := by
  obtain ⟨a, s⟩ := q
  fin_cases a <;> cases s <;> rfl

theorem dirIndex_lt (q : Direction 3) : dirIndex q < 6 := by
  obtain ⟨a, s⟩ := q
  fin_cases a <;> cases s <;> decide

theorem translate_step_cellPos' {o : Position 3} {i : ℕ} {e : Entry} {k : ℕ} (hk : k < 6) :
    Position.translate (dirOf k).step (cellPos o i e) =
      o + pos (32 * (i : ℤ) + (e.x + dx k)) (e.y + dy k) (e.z + dz k) := by
  rw [step_dirOf hk]
  funext a
  fin_cases a <;> simp [Position.translate, cellPos, pos, Matrix.vecHead, Matrix.vecTail] <;> ring

section Exposed

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

/-- Checked occupancy is real occupancy. -/
theorem occupied_of_occB {i : ℕ} (hi : i < w.length) {x y z : ℤ}
    (hocc : occB T (i == 0) (i + 1 == w.length) (colTemplate T w i) x y z = true) :
    (seedManifest T o w).raw (o + pos (32 * (i : ℤ) + x) y z) ≠ none := by
  simp only [occB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
    at hocc
  rcases hocc with (⟨e', he', hat⟩ | ⟨hf, hprev⟩) | ⟨hl, hnext⟩
  · obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
    have h := raw_cellPos hT o w hi he'
    rw [show cellPos o i e' = o + pos (32 * (i : ℤ) + x) y z from
      cellPos_eq_pos_iff.mpr ⟨by rw [hx], hy, hz⟩] at h
    simp [h]
  · have hi0 : i ≠ 0 := by simpa using hf
    have hlast : (i - 1 + 1 == w.length) = false := by
      simpa using (by omega : i - 1 + 1 ≠ w.length)
    have hsel := (allBool_iff _).mp ((allBool_iff _).mp hprev (w.getD (i - 1) false))
      (i - 1 == 0)
    simp only [List.any_eq_true] at hsel
    obtain ⟨e', he', hat⟩ := hsel
    have he'' : e' ∈ colTemplate T w (i - 1) := by
      unfold colTemplate; rw [hlast]; exact he'
    obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
    have h := raw_cellPos hT o w (by omega) he''
    rw [show cellPos o (i - 1) e' = o + pos (32 * (i : ℤ) + x) y z from
      cellPos_eq_pos_iff.mpr ⟨by rw [hx]; omega, hy, hz⟩] at h
    simp [h]
  · have hi1 : i + 1 < w.length := by
      have : i + 1 ≠ w.length := by simpa using hl
      omega
    have hsel := (allBool_iff _).mp ((allBool_iff _).mp hnext (w.getD (i + 1) false))
      (i + 1 + 1 == w.length)
    simp only [List.any_eq_true] at hsel
    obtain ⟨e', he', hat⟩ := hsel
    have he'' : e' ∈ colTemplate T w (i + 1) := by
      unfold colTemplate
      rw [show (i + 1 == 0) = false by simp]
      exact he'
    obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
    have h := raw_cellPos hT o w hi1 he''
    rw [show cellPos o (i + 1) e' = o + pos (32 * (i : ℤ) + x) y z from
      cellPos_eq_pos_iff.mpr ⟨by rw [hx]; push_cast; ring, hy, hz⟩] at h
    simp [h]

variable {code : ℕ} (hE : exposedB T code = true)

include hE

omit hT in
theorem exposed_faces (b f l : Bool) : facesB T b f l = true :=
  (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp
    (Bool.and_eq_true_iff.mp hE).1 b) f) l

/-- **Exposed faces.** For every word, a nonblank face of a seed tile that
points into an empty cell is the `zp` face of the gate. -/
theorem seedManifest_exposed {p : Position 3} {t : PTile}
    (hp : (seedManifest T o w).raw p = some t) {q : Direction 3} {ℓ : Label}
    (hq : t q = some ℓ)
    (hempty : (seedManifest T o w).raw (Position.translate q.step p) = none) :
    p = gateCell o ∧ q = dirOf 5 := by
  have hsupp : p ∈ (seedManifest T o w).raw.support := by
    simp [Configuration.support, hp]
  obtain ⟨i, hi, e, he, rfl⟩ := support_cell o w hsupp
  have ht : t = e.tile := by
    rw [raw_cellPos hT o w hi he] at hp
    exact (Option.some.inj hp).symm
  subst ht
  set k := dirIndex q with hk_def
  have hk : k < 6 := dirIndex_lt q
  have hqk : q = dirOf k := (dirOf_dirIndex q).symm
  have hcode : e.code k ≠ 0 := by
    intro h0
    simp [Entry.tile, ← hk_def, h0, decodePort] at hq
  have hfaces := exposed_faces hE (w.getD i false) (i == 0) (i + 1 == w.length)
  simp only [facesB, List.all_eq_true] at hfaces
  have hek := hfaces e he k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, beq_iff_eq] at hek
  rcases hek with (h0 | hport) | hocc
  · exact absurd h0 hcode
  · simp only [portFaceB, Bool.and_eq_true, beq_iff_eq] at hport
    obtain ⟨⟨⟨hi0, _⟩, hat⟩, hk5⟩ := hport
    have hi0 : i = 0 := by simpa using hi0
    subst hi0
    obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
    refine ⟨cellPos_eq_pos_iff.mpr ⟨by rw [hx]; simp, hy, hz⟩, ?_⟩
    rw [hqk, hk5]
  · exfalso
    apply occupied_of_occB hT o w hi hocc
    rw [← translate_step_cellPos' hk, ← hqk]
    exact hempty

/-- The gate carries label `code` on its `zp` face. -/
theorem seedManifest_gate (hw : w ≠ []) :
    ∃ t : PTile, (seedManifest T o w).raw (gateCell o) = some t ∧ t (dirOf 5) = some code := by
  have hL : 0 < w.length := List.length_pos_iff.mpr hw
  have hport := (Bool.and_eq_true_iff.mp hE).2
  have hb := (allBool_iff _).mp ((allBool_iff _).mp hport (w.getD 0 false)) (0 + 1 == w.length)
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨e, he, ⟨_, hat⟩, hc⟩, _⟩ := hb
  obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
  refine ⟨e.tile, ?_, ?_⟩
  · have h := raw_cellPos hT o w hL (e := e) he
    rwa [show cellPos o 0 e = gateCell o from
      cellPos_eq_pos_iff.mpr ⟨by rw [hx]; simp, hy, hz⟩] at h
  · change decodePort (e.code (dirIndex (dirOf 5))) = some code
    rw [dirIndex_dirOf (by norm_num)]
    change decodePort e.c5 = some code
    rw [hc]
    rfl

end Exposed

theorem tile_mem_tileSet {T : Templates} {b f l : Bool} {e : Entry} (he : e ∈ T b f l) :
    e.tile ∈ tileSet T := by
  unfold tileSet
  rw [List.mem_toFinset]
  refine List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨(b, f, l), ?_, he⟩, rfl⟩
  cases b <;> cases f <;> cases l <;> simp [allVars]

end Tile.Construction.Seed.Columns



end

-- source: Tile.Construction.Seed.MacroSeedGlue
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedGlue

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

section Sub

variable {α : Type} [DecidableEq α]

/-- Every occupied cell of a manifest's raw assembly comes from a listed cell. -/
theorem raw_eq_some_mem {M : Manifest 3 α} {p : Position 3} {t : PhysicalTile 3 α}
    (h : M.raw p = some t) : ∃ c ∈ M, c.position = p ∧ c.tile = t := by
  induction M with
  | nil => simp [Manifest.raw, Configuration.empty] at h
  | cons c rest ih =>
      rw [Manifest.raw] at h
      by_cases hp : p = c.position
      · subst hp
        rw [Configuration.place_same] at h
        exact ⟨c, List.mem_cons_self .., rfl, Option.some.inj h⟩
      · rw [Configuration.place_of_ne _ _ hp] at h
        obtain ⟨c', hc', h1, h2⟩ := ih h
        exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- Every listed position is occupied. -/
theorem raw_ne_none_of_mem {M : Manifest 3 α} {c : SeedCell 3 α} (hc : c ∈ M) :
    M.raw c.position ≠ none := by
  induction M with
  | nil => simp at hc
  | cons d rest ih =>
      rw [Manifest.raw]
      by_cases hp : c.position = d.position
      · rw [hp, Configuration.place_same]; simp
      · rw [Configuration.place_of_ne _ _ hp]
        rcases List.mem_cons.mp hc with rfl | hc
        · exact absurd rfl hp
        · exact ih hc

end Sub

section Move

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem move_injective (k : QuarterTurn) (v : Position 3) : Function.Injective (move k v) := by
  intro p q h
  unfold move Position.translate at h
  exact k.rotatePosition_injective (add_left_cancel h)

end Move

end Tile.Construction.Seed.MacroSeedGlue



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Construction.Seed.ColumnsFast
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

/-- Inside the window the key determines the coordinates. -/
theorem wKey_inj {x y z x' y' z' : ℤ} (h1 : inWin x y z = true) (h2 : inWin x' y' z' = true)
    (h : wKey x y z = wKey x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  simp only [inWin, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  simp only [wKey] at h
  omega

theorem testBit_foldl_entry (k : ℕ) : ∀ (l : List Entry) (m : ℕ),
    (l.foldl (fun m e => m ||| 2 ^ entryKey e) m).testBit k = true →
      m.testBit k = true ∨ ∃ e ∈ l, entryKey e = k := by
  intro l
  induction l with
  | nil => intro m h; exact Or.inl h
  | cons e l ih =>
      intro m h
      rcases ih _ h with h' | ⟨e', he', hk⟩
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h'
        rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨e, List.mem_cons_self, by simpa using h'⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hk⟩

/-- A key in the mask comes from a listed entry. -/
theorem exists_of_testBit_entryMask {l : List Entry} {k : ℕ}
    (h : (entryMask l).testBit k = true) : ∃ e ∈ l, entryKey e = k := by
  rcases testBit_foldl_entry k l 0 h with h' | h'
  · simp at h'
  · exact h'

theorem distinctBits_sound : ∀ (ks : List ℕ) (m : ℕ), distinctBits ks m = true →
    (∀ x ∈ ks, m.testBit x = false) ∧ ks.Nodup := by
  intro ks
  induction ks with
  | nil => intro m _; simp
  | cons k ks ih =>
      intro m h
      simp only [distinctBits, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hk, hrest⟩ := h
      obtain ⟨h1, h2⟩ := ih _ hrest
      have hx : ∀ x ∈ ks, m.testBit x = false ∧ x ≠ k := by
        intro x hx
        have := h1 x hx
        rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
        exact ⟨this.1, fun hxk => by simp [hxk] at this⟩
      refine ⟨?_, ?_⟩
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact hk
        · exact (hx x hx').1
      · exact List.nodup_cons.mpr ⟨fun hmem => (hx k hmem).2 rfl, h2⟩

/-- Two entries with the same coordinates have the same key. -/
theorem entryKey_eq_of_sameCoord {e e' : Entry} (h : sameCoord e e' = true) :
    entryKey e = entryKey e' := by
  simp only [sameCoord, Bool.and_eq_true, beq_iff_eq] at h
  simp only [entryKey, wKey, h.1.1, h.1.2, h.2]

/-- Distinct keys give distinct coordinates. -/
theorem nodupB_of_keys : ∀ (l : List Entry), (l.map entryKey).Nodup → nodupB l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e l ih =>
      intro h
      obtain ⟨hk, hl⟩ := List.nodup_cons.mp h
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      refine ⟨fun e' he' => ?_, ih hl⟩
      by_contra hc
      rw [Bool.not_eq_false] at hc
      exact hk (List.mem_map.mpr ⟨e', he', (entryKey_eq_of_sameCoord hc).symm⟩)

theorem nodupB_of_fast {l : List Entry} (h : nodupFast l = true) : nodupB l = true :=
  nodupB_of_keys l (distinctBits_sound _ _ h).2

theorem bridgeB_of_at {tm : List Entry} {w : ℕ × ℕ × ℕ} (h : bridgeAt tm w = true) :
    bridgeB tm = true := by
  unfold bridgeAt at h
  split at h
  · rename_i eB eA hB hA
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hmB := List.mem_of_getElem? hB
    have hmA := List.mem_of_getElem? hA
    simp only [bridgeB, List.any_eq_true, Bool.and_eq_true]
    refine ⟨eB, hmB, h1, eA, hmA, by simp [h2], ?_⟩
    exact ⟨w.2.2, List.mem_range.mpr h3, h4⟩
  · exact absurd h (by simp)

theorem any_atB_of_occAt {tm : List Entry} {x y z : ℤ} (hw : templateInWin tm = true)
    (h : occAt tm x y z = true) : tm.any (fun e' => atB e' x y z) = true := by
  simp only [occAt, Bool.and_eq_true] at h
  obtain ⟨e, he, hk⟩ := exists_of_testBit_entryMask h.2
  have hwe := List.all_eq_true.mp hw e he
  obtain ⟨hx, hy, hz⟩ := wKey_inj hwe h.1 hk
  exact List.any_eq_true.mpr ⟨e, he, by simp [atB, hx, hy, hz]⟩

theorem templateInWin_of_all {T : Templates} (h : allInWin T = true) (b f l : Bool) :
    templateInWin (T b f l) = true :=
  (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h b) f) l

theorem occB_of_fast {T : Templates} (hw : allInWin T = true) {f l : Bool} {tm : List Entry}
    (hm : templateInWin tm = true) {x y z : ℤ} (h : occFast T f l tm x y z = true) :
    occB T f l tm x y z = true := by
  unfold occFast at h
  unfold occB
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with (h | ⟨hf, h⟩) | ⟨hl, h⟩
  · exact Or.inl (Or.inl (any_atB_of_occAt hm h))
  · refine Or.inl (Or.inr ⟨hf, ?_⟩)
    refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f' => ?_
    exact any_atB_of_occAt (templateInWin_of_all hw b f' false)
      ((allBool_iff _).mp ((allBool_iff _).mp h b) f')
  · refine Or.inr ⟨hl, ?_⟩
    refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun l' => ?_
    exact any_atB_of_occAt (templateInWin_of_all hw b false l')
      ((allBool_iff _).mp ((allBool_iff _).mp h b) l')

theorem facesB_of_fast {T : Templates} (hw : allInWin T = true) {b f l : Bool}
    (h : facesFast T b f l = true) : facesB T b f l = true := by
  unfold facesFast at h
  unfold facesB
  rw [List.all_eq_true] at h ⊢
  intro e he
  have h1 := h e he
  rw [List.all_eq_true] at h1 ⊢
  intro k hk
  have h2 := h1 k hk
  simp only [Bool.or_eq_true] at h2 ⊢
  rcases h2 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr (occB_of_fast hw (templateInWin_of_all hw b f l) h2)

theorem exposedB_of_fast {T : Templates} {code : ℕ} (h : exposedFast T code = true) :
    exposedB T code = true := by
  simp only [exposedFast, Bool.and_eq_true] at h
  obtain ⟨⟨hw, hf⟩, hp⟩ := h
  unfold exposedB
  rw [hp, Bool.and_true]
  refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr fun l => ?_
  exact facesB_of_fast hw ((allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp hf b) f) l)

theorem templateB_of_fast {T : Templates} {W : BridgeWit} {b f l : Bool}
    (h : templateFast T W b f l = true) : templateB T b f l = true := by
  simp only [templateFast, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hw⟩, hx⟩, hf⟩, hb⟩, he⟩ := h
  simp only [templateB, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨nodupB_of_fast hn, hw⟩, hx⟩, hf⟩, ?_⟩, he⟩
  rcases hb with hb | hb
  · exact Or.inl hb
  · exact Or.inr (bridgeB_of_at hb)

theorem checksB_of_fast {T : Templates} {W : BridgeWit} (h : checksFast T W = true) :
    checksB T = true := by
  simp only [checksFast, Bool.and_eq_true] at h
  unfold checksB
  rw [Bool.and_eq_true]
  refine ⟨(allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr fun l =>
    templateB_of_fast ((allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h.1 b) f) l), h.2⟩

end Tile.Construction.Seed.Columns



end

-- source: Tile.Construction.Seed.ColumnsTdnGenerated
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ColumnsTdn

open Tile.Construction.Seed.Columns

/-- All finite obligations of the eight templates, decided by the kernel (linear-pass form, `Tile.Construction.Seed.ColumnsFast`). -/
theorem templates_checks : checksB templates = true :=
  checksB_of_fast (W := bridgeWit) (by decide +kernel)

theorem portCode_name : labelName[portCode]? = some "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by decide

/-- The exposed-face obligations of the eight templates, decided by the kernel. -/
theorem templates_exposed : exposedB templates portCode = true :=
  exposedB_of_fast (by decide +kernel)

end Tile.Construction.Seed.ColumnsTdn



end

-- source: Tile.Construction.Seed.MacroSeedBranch
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.Columns

section MapChecks

variable (F : Entry → Entry)

variable {F}

theorem nodupB_map (hK : KeepsShape F) : ∀ l : List Entry, nodupB (l.map F) = nodupB l
  | [] => rfl
  | e :: rest => by
    simp only [List.map_cons, nodupB, List.all_map, Function.comp_def, sameCoord, hK.x, hK.y,
      hK.z, nodupB_map hK rest]

theorem adjB_map (hK : KeepsShape F) (l l' : List Entry) :
    adjB (l.map F) (l'.map F) = adjB l l' := by
  simp only [adjB, List.filter_map, List.all_map, Function.comp_def, hK.x, hK.y, hK.z]

theorem rootZ_map (hK : KeepsShape F) (T : Templates) :
    rootZ (fun b f l => (T b f l).map F) = rootZ T := by
  unfold rootZ
  dsimp only
  rw [List.find?_map]
  have hp : ((fun e : Entry => !e.route && e.pd == 6) ∘ F) = fun e => !e.route && e.pd == 6 := by
    funext e
    simp only [Function.comp_apply, hK.route, hK.pd]
  rw [hp]
  cases List.find? (fun e : Entry => !e.route && e.pd == 6) (T false true false) with
  | none => rfl
  | some e => exact hK.z e

theorem anchorB_map (hK : KeepsShape F) (T : Templates) (e : Entry) :
    anchorB (fun b f l => (T b f l).map F) (F e) = anchorB T e := by
  unfold anchorB
  rw [rootZ_map hK T, hK.route, hK.x, hK.y, hK.z]

variable {T : Templates} {P : Entry → Prop}
  (hP : ∀ b f l, ∀ e ∈ T b f l, P e)
  (hL : ∀ e e', P e → P e' → ∀ (k : ℕ) (s : ℤ), (s = 0 ∨ s = 32) → (e.route = true ∨ k = e.pd) →
    linkB e e' k s = true → linkB (F e) (F e') k s = true)

include hP hL

theorem parentB_map (hK : KeepsShape F) (first : Bool) (pre : List Entry) (e : Entry)
    (hpre : ∀ e' ∈ pre, P e') (he : P e) (h : parentB T first pre e = true) :
    parentB (fun b f l => (T b f l).map F) first (pre.map F) (F e) = true := by
  unfold parentB at h ⊢
  rw [hK.pd, hK.prev]
  split_ifs at h ⊢
  · simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    simp only [prevOK, allBool, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h2 ⊢
    intro b hb f hf
    obtain ⟨e', he', hr, hl⟩ := h2 b hb f hf
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · rw [hK.pd]
      exact hL e e' he (hP b f false e' he') _ _ (Or.inr rfl) (Or.inr rfl) hl
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨e', he', hr, hl⟩ := h
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · exact hL e e' he (hpre e' he') _ _ (Or.inl rfl) (Or.inr rfl) hl
  · rw [anchorB_map hK T e]
    exact h

theorem walkB_map (hK : KeepsShape F) (first : Bool) :
    ∀ pre l : List Entry, (∀ e ∈ pre, P e) → (∀ e ∈ l, P e) → walkB T first pre l = true →
      walkB (fun b f l => (T b f l).map F) first (pre.map F) (l.map F) = true
  | _, [], _, _, _ => rfl
  | pre, e :: rest, hpre, hl, h => by
    simp only [walkB, Bool.and_eq_true] at h
    simp only [List.map_cons, walkB, Bool.and_eq_true]
    refine ⟨parentB_map hP hL hK first pre e hpre (hl e List.mem_cons_self) h.1, ?_⟩
    have ih := walkB_map hK first (e :: pre) rest
      (fun e' he' => by
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hl _ List.mem_cons_self
        · exact hpre e' he')
      (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) h.2
    simpa only [List.map_cons] using ih

theorem bridgeB_map (hK : KeepsShape F) (l : List Entry) (hl : ∀ e ∈ l, P e)
    (h : bridgeB l = true) : bridgeB (l.map F) = true := by
  simp only [bridgeB, List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨eB, hB, hr, eA, hA, hr', k, hk, hlk⟩ := h
  refine ⟨F eB, List.mem_map_of_mem hB, by rw [hK.route]; exact hr, F eA,
    List.mem_map_of_mem hA, by rw [hK.route]; exact hr', k, hk, ?_⟩
  exact hL eB eA (hl _ hB) (hl _ hA) k 0 (Or.inl rfl) (Or.inl hr) hlk

/-- **The template checks carry over along a map that keeps the shape and the used links.** -/
theorem checksB_map (hK : KeepsShape F) (hT : checksB T = true) :
    checksB (fun b f l => (T b f l).map F) = true := by
  unfold checksB
  rw [Bool.and_eq_true]
  constructor
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun l => ?_
    have h := checks_template hT b f l
    unfold templateB at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [nodupB_map hK]
      exact h.1.1.1.1.1
    · exact walkB_map hP hL hK f [] (T b f l) (by simp) (hP b f l) h.1.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.2
    · cases l
      · rfl
      · have hb : bridgeB (T b f true) = true := by simpa using h.1.2
        simpa using bridgeB_map hP hL hK (T b f true) (hP b f true) hb
    · simpa only [List.isEmpty_map] using h.2
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun b' => (allBool_iff _).mpr fun l' => ?_
    dsimp only
    rw [adjB_map hK]
    exact checks_adj hT b f b' l'

end MapChecks

theorem headFix_keeps : KeepsShape headFix where
  x e := by unfold headFix; split_ifs <;> rfl
  y e := by unfold headFix; split_ifs <;> rfl
  z e := by unfold headFix; split_ifs <;> rfl
  route e := by unfold headFix; split_ifs <;> rfl
  pd e := by unfold headFix; split_ifs <;> rfl
  prev e := by unfold headFix; split_ifs <;> rfl

/-- `headFix` changes no face code but `zm` (index `4`). -/
theorem headFix_code (e : Entry) (j : ℕ) (hj : j ≠ 4) : (headFix e).code j = e.code j := by
  unfold headFix
  split_ifs
  · match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, h => exact absurd rfl h
    | n + 5, _ => rfl
  · rfl

/-- The head is in every first-column template. -/
theorem head_mem : ∀ b l : Bool, headEntry ∈ branchTemplates b true l := fun b l =>
  List.mem_of_getElem? (show (branchTemplates b true l)[214 + (if l then 2 else 0)]? =
    some headEntry by cases b <;> cases l <;> decide +kernel)

/-- **Coordinate bounds of every branch-template entry.** -/
theorem branchTemplates_bounds : ∀ b f l : Bool, ∀ e ∈ branchTemplates b f l,
    -41 ≤ e.x ∧ e.x ≤ 32 ∧ -39 ≤ e.y ∧ e.y ≤ 25 ∧ -1 ≤ e.z ∧ e.z ≤ 18 ∧ e.z ≠ -14 ∧
      (e.x = -41 → e.y = -39 → e = headEntry) := by
  decide +kernel

/-- The links the checks use are kept by `headFix`. -/
theorem headFix_link (e e' : Entry) (he : ∃ b f l, e ∈ tdnTemplates b f l)
    (he' : ∃ b f l, e' ∈ tdnTemplates b f l) (k : ℕ) (s : ℤ) (hs : s = 0 ∨ s = 32)
    (hk : e.route = true ∨ k = e.pd) (h : linkB e e' k s = true) :
    linkB (headFix e) (headFix e') k s = true := by
  have hB : ∀ e, (∃ b f l, e ∈ tdnTemplates b f l) →
      -41 ≤ e.x ∧ (e.x = -41 → e.y = -39 → headFix e = headEntry) := by
    rintro e ⟨b, f, l, hm⟩
    have := branchTemplates_bounds b f l (headFix e) (List.mem_map_of_mem hm)
    rw [headFix_keeps.x, headFix_keeps.y] at this
    exact ⟨this.1, this.2.2.2.2.2.2.2⟩
  rw [linkB_iff] at h ⊢
  obtain ⟨hk6, hx, hy, hz, hc0, hc⟩ := h
  rw [headFix_keeps.x, headFix_keeps.x, headFix_keeps.y, headFix_keeps.y, headFix_keeps.z,
    headFix_keeps.z]
  -- the code of `e` across `k`
  have hck : (headFix e).code k = e.code k := by
    by_cases h4 : k = 4
    · subst h4
      by_cases hH : e.x = -41 ∧ e.y = -39
      · have hE := (hB e he).2 hH.1 hH.2
        have hpd : e.pd = 3 := by rw [← headFix_keeps.pd, hE] <;> rfl
        have hr : e.route = false := by rw [← headFix_keeps.route, hE] <;> rfl
        rcases hk with hk | hk
        · rw [hr] at hk; exact absurd hk (by decide)
        · omega
      · unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · exact headFix_code e k h4
  -- the code of `e'` across `opp k`
  have hck' : (headFix e').code (opp k) = e'.code (opp k) := by
    by_cases h5 : k = 5
    · subst h5
      by_cases hH : e'.x = -41 ∧ e'.y = -39
      · exfalso
        have hE' := (hB e' he').2 hH.1 hH.2
        have hz' : e'.z = 7 := by rw [← headFix_keeps.z, hE'] <;> rfl
        have d1 : dx 5 = 0 := rfl
        have d2 : dy 5 = 0 := rfl
        have d3 : dz 5 = 1 := rfl
        have hlo := (hB e he).1
        have hex : e.x = -41 := by rcases hs with rfl | rfl <;> omega
        have hE := (hB e he).2 hex (by omega)
        have hz7 : e.z = 7 := by rw [← headFix_keeps.z, hE] <;> rfl
        omega
      · show (headFix e').code 4 = e'.code 4
        unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · apply headFix_code
      intro h4
      apply h5
      interval_cases k <;> simp_all [opp]
  exact ⟨hk6, hx, hy, hz, by rw [hck]; exact hc0, by rw [hck, hck']; exact hc⟩

/-- The eight template checks hold for the branch-head templates: carried over from the
committed `Tile.Construction.Seed.ColumnsTdn.templates_checks` along `headFix`. -/
theorem branchTemplates_checks : checksB branchTemplates = true :=
  checksB_map (F := headFix) (T := tdnTemplates) (P := fun e => ∃ b f l, e ∈ tdnTemplates b f l)
    (fun b f l e he => ⟨b, f, l, he⟩) headFix_link headFix_keeps
        Tile.Construction.Seed.ColumnsTdn.templates_checks

end Tile.Construction.Seed.MacroSeedBranch



end

-- source: Tile.Simulation.PlatformIndex
section

namespace Tile

namespace Simulation

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

namespace PlatformTileIndex

variable {platform : TilePlatform d Label}

@[simp]
theorem tileOf_idOf (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    index.tileOf (index.idOf tile htile) = tile :=
  Fintype.choose_spec (fun i => index.tileOf i = tile)
    (index.existsUnique_tileOf htile)

end PlatformTileIndex

end Simulation

end Tile



end

-- source: Tile.Simulation.ProgramData
section

namespace Tile

namespace Blocks

namespace Representation

end Representation

end Blocks

namespace Simulation

open ATAM

universe v

namespace SeedPlacementCode

end SeedPlacementCode

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- In a list whose images under `f` are pairwise distinct, searching for the
first element with a given image finds exactly the element that has it. -/
theorem find?_eq_of_mem_of_nodup {α β : Type*} [DecidableEq β]
    (f : α → β) : ∀ (l : List α) (a : α), a ∈ l → (l.map f).Nodup →
      l.find? (fun e => decide (f e = f a)) = some a := by
  intro l
  induction l with
  | nil => intro a hmem _; exact absurd hmem (by simp)
  | cons head tail ih =>
      intro a hmem hnodup
      rw [List.map_cons, List.nodup_cons] at hnodup
      by_cases hhead : f head = f a
      · rw [List.find?_cons_of_pos (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · rfl
        · exact absurd (List.mem_map.mpr ⟨a, htail, hhead.symm⟩) hnodup.1
      · rw [List.find?_cons_of_neg (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact absurd rfl hhead
        · exact ih a htail hnodup.2

/-- Occupancy for a listed placement.  `decodeSeed` takes the *first* placement
whose position matches, so a listed placement is honoured exactly when no
earlier placement claims its cell.  Position `Nodup` is the usual way to supply
that, and it is what a seed manifest has to prove anyway. -/
theorem decodeSeed_eq_of_mem_of_nodup {program : ProgramData}
    {index : PlatformTileIndex platform} {entry : SeedPlacementCode}
    (hmem : entry ∈ program.seed)
    (hnodup : (program.seed.map fun e => e.position (d := d)).Nodup) :
    program.decodeSeed index (entry.position d) =
      some (index.decodeTileId entry.tileId) := by
  simp only [decodeSeed]
  rw [find?_eq_of_mem_of_nodup (fun e => e.position (d := d)) program.seed entry
    hmem hnodup]

end ProgramData

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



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

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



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

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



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

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

end Tile.Construction.Chain.RetentionCommit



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

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Prefix.PrefixeTypedEven
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail (markerPiece markerTile markerIncoming markerOutgoing)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem pure_tile2 {d1 d2 : Direction 3} {g1 g2 : NorthPort} (h1 : NorthEven g1)
    (h2 : NorthEven g2) : PureE (tile2 d1 (.north g1) d2 (.north g2)) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h
  · cases h; exact ⟨_, rfl, h1⟩
  · cases h; exact ⟨_, rfl, h2⟩

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- A pure tile is even. -/
theorem allEven_of_pure {t : PhysicalTile 3 Label} (ht : PureE t) : AllEven t := by
  intro e l h
  obtain ⟨g, rfl, hg⟩ := ht e l h
  exact hg

/-- The double `downlabel` wrapper of a raw north cell is even. -/
theorem allEven_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureE t) :
    AllEven (wrapNative s t) := by
  intro e l h
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := ht e x hx
    exact hg
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, hg⟩ := ht e l h
    exact hg

theorem raw_pure (s : State) (b : Bool) (role : Role) : PureE (rawTile false s b role) := by
  intro e l h
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl⟩

/-- The patched even reader away from the initial LU cell: no entry route. -/
theorem patched_even (s : State) (b : Bool) (role : Role)
    (hc : ¬ (s = State.head ∧ role = Role.lu)) : AllEven (readerTile false s b role) := by
  intro e l h
  unfold Tile.Construction.Prefix.PrefixStructuralReader.readerTile at h
  split_ifs at h with h1 h2 h3
  · exfalso
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h2
    exact hc h2.1
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := raw_pure s b role e x hx
    exact hg
  · obtain ⟨g, rfl, hg⟩ := raw_pure s b role e l h
    exact hg

/-- The direct even reader (native initial LU, patched elsewhere). -/
theorem reader_even (s : State) (b : Bool) (role : Role) :
    AllEven (Tile.Construction.Prefix.EvenStation.reader s b role) := by
  by_cases hc : s = State.head ∧ role = Role.lu
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_pos hc]
    exact allEven_of_pure (raw_pure s b role)
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_neg hc]
    exact patched_even s b role hc

theorem northRun_pure (s : State) (b : Bool) (i : Fin (northRunCount b (step s b).1)) :
    PureE (northRunTile false s b i) := by
  intro e l h
  simp only [northRunTile, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem rawStore_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ rawStorePiece false s b) : PureE t := by
  have hh : ∀ a ∈ rawStorePiece false s b, PureE a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | exact fun _ he => absurd he List.not_mem_nil
      | (intro i hi; exact northRun_pure s b i)
      | (intro e l hl
         try simp only [startTile, bridgeStartTile, northCornerTile,
           Bool.false_eq_true, ↓reduceIte, tile2] at hl
         split_ifs at hl <;> (((cases hl <;> exact ⟨_, rfl, rfl⟩))))
  exact hh (q, t) hm

theorem storeBridge_pure (s : State) (b : Bool) : PureE (storeBridge false s b).2 := by
  intro e l h
  simp only [storeBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStoreTile_pure (s : State) (b : Bool) (q : Position 3)
    {t : PhysicalTile 3 Label} (ht : PureE t) : PureE (shiftedStoreTile false s b q t) := by
  intro e l h
  simp only [shiftedStoreTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStore_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedStorePiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedStorePiece, List.mem_flatMap] at hm
  obtain ⟨⟨q0, t0⟩, h0, hm⟩ := hm
  have ht0 : PureE t0 := rawStore_pure s b q0 t0 h0
  dsimp only at hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact storeBridge_pure s b
    · rw [List.mem_singleton] at hm
      subst hm
      exact shiftedStoreTile_pure s b q0 ht0
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedStoreTile_pure s b q0 ht0

theorem nativeStore_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeStoreTile false s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem double_even (s : State) (b : Bool) :
    ∀ m ∈ Tile.Construction.Prefix.EvenStation.doublePiece s b, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : Tile.Construction.Prefix.EvenStation.doubleTile s b i e = some l := h
  unfold Tile.Construction.Prefix.EvenStation.doubleTile at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem returnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) : PureE (returnTile false s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    PureE (shiftedReturnTile false s b i) := by
  intro e l h
  simp only [shiftedReturnTile] at h
  split_ifs at h
  all_goals first
    | exact returnTile_pure s b i e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem returnBridge_pure (s : State) (b : Bool) : PureE (returnBridge false s b).2 := by
  intro e l h
  simp only [returnBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturn_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedReturnPiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedReturnPiece, List.mem_flatMap] at hm
  obtain ⟨i, -, hm⟩ := hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact shiftedReturnTile_pure s b i
    · rw [List.mem_singleton] at hm
      subst hm
      exact returnBridge_pure s b
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedReturnTile_pure s b i

theorem nativeReturn_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeReturnTile false s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem loTail_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedLoTail false s b) : PureE t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals exact pure_tile2 (by exact rfl) (by exact rfl)

theorem nativeLo_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeLoTile false s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem marker_even (next : State) : ∀ m ∈ markerPiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile false next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem guide_even (next : State) : ∀ m ∈ guidePiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile false next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem firstGuide_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : AllEven t) : AllEven (firstGuideTile false s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem fork_even (s : State) (b : Bool) : AllEven (forkTile false s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem native_even (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b) : AllEven t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r, -, he⟩ := List.mem_map.mp h
    cases he
    exact reader_even s b r
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeStore_even s b q0 (shiftedStore_pure s b _ hm)
  · exact double_even s b _ (mem_ite_nil h)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeReturn_even s b q0 (shiftedReturn_pure s b _ hm)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeLo_even s b q0 (loTail_pure s b q0 t0 hm)

/-- The three label shapes of the repaired even BACKWRITE detour.  The predicate is a variable,
so that the case dispatch compares label terms only and never unfolds a spelling. -/
theorem detour_cases (P : String → Prop) (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : P ℓ := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (have he := Option.some.inj h
       subst he
       first
         | exact hin
         | exact hres
         | exact hedge _)

end Tile.Construction.Prefix.PrefixeTypedEven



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

attribute [local irreducible] stockG

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem stemmed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : StemC pc) :
    Stemmed p := by
  subst hp
  unfold Stemmed
  rw [String.toList_ofList]
  exact h

/-- `Stemmed` is stable under appending. -/
theorem Stemmed.append {ℓ : String} (h : Stemmed ℓ) (x : String) : Stemmed (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  refine ⟨p, hp, hpre.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem closed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : ClosedC pc) :
    Closed p := by
  subst hp
  unfold Closed
  rw [String.toList_ofList]
  exact h

/-- A closed right factor closes the concatenation. -/
theorem Closed.of_append (a : String) {b : String} (h : Closed b) : Closed (a ++ b) := by
  unfold Closed at h ⊢
  have hb : b.toList ≠ [] := by
    intro h0
    rw [h0] at h
    cases h
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]
  exact h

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

/-- **Every Q6SER typed label of the even station grammar is shaped.**  The parity hypothesis
`EvenL` is used at the LO role only, whose stem runs to the state-name root. -/
theorem labelSpell_shaped (l : Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (h : Tile.Construction.Prefix.PrefixeTypedEven.EvenL l) :
    Shaped (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north g =>
    cases g with
    | lo p s n =>
      replace h : p = false := h
      subst h
      obtain ⟨r, hr⟩ := q6ser_name_stem s
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase, Tile.Construction.Prefix.Spelling.stateSpell,
        Tile.Construction.Prefix.Spelling.paritySpell]
      simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
        String.reduceAppend]
      ((
          (try simp only [← String.append_assoc, String.reduceAppend]
           refine ⟨?_, ?_⟩
           · repeat (first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | apply Stemmed.append)
           · first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                              exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                  (by decide +kernel)))))))
    | _ =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.northPortSpell,
          Tile.Construction.Prefix.Spelling.northBase]
      ((
          (try simp only [← String.append_assoc, String.reduceAppend]
           refine ⟨?_, ?_⟩
           · repeat (first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | apply Stemmed.append)
           · first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                              exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                  (by decide +kernel)))))))
  | guide p s port =>
    cases port <;>
      (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.guidePortSpell]
       ((
           (try simp only [← String.append_assoc, String.reduceAppend]
            refine ⟨?_, ?_⟩
            · repeat (first
                | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                      exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                          (by decide +kernel)))
                | apply Stemmed.append)
            · first
                | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                      exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                          (by decide +kernel)))
                | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                               exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                   (by decide +kernel))))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))

/-- The even spelling differs from `labelSpell` at the two private BACKWRITE ports only. -/
theorem evenSpell_shaped (l : Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (h : Tile.Construction.Prefix.PrefixeTypedEven.EvenL l) :
    Shaped (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn =>
    show Shaped "c43-r1-Q6SER[backwrite,e,in]"
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  case backwriteResume =>
    show Shaped "c43-r1-Q6SER[backwrite,e,resume]"
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  all_goals exact labelSpell_shaped _ h

theorem backwriteEdge_shaped (i : Nat) : Shaped (Tile.Construction.Prefix.EvenStation.backwriteEdge
    i) := by
  show Shaped ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]")
  ((
      (try simp only [← String.append_assoc, String.reduceAppend]
       refine ⟨?_, ?_⟩
       · repeat (first
           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                 exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                     (by decide +kernel)))
           | apply Stemmed.append)
       · first
           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                 exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                     (by decide +kernel)))
           | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                          exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                              (by decide +kernel)))))))

/-- The spelled faces of an even typed tile are shaped. -/
theorem spellTile_shaped {t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label}
    (ht : Tile.Construction.Prefix.PrefixeTypedEven.AllEven t) (e : Direction 3) (ℓ : String)
    (h : Tile.Construction.Prefix.EvenStation.spellTile t e = some ℓ) : Shaped ℓ := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  exact evenSpell_shaped l (ht e l hl)

/-- **Every face label of an even station piece is shaped.**  The station spells its typed
tiles by `evenSpell` (all of them even, by the generator walk of
`Tile.Construction.Prefix.PrefixeTypedEven`), and the repaired BACKWRITE detour by three direct
literals. -/
theorem stationPiece_shaped (s : Tile.Construction.Prefix.State.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s
        b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : Shaped ℓ := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_shaped ?_ e ℓ h
    rcases List.mem_append.mp hsource with hn | hn
    · exact Tile.Construction.Prefix.PrefixeTypedEven.native_even s b q0 t0 hn
    · exact Tile.Construction.Prefix.PrefixeTypedEven.marker_even _ _
        (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hn)
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hm)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases Shaped
        (evenSpell_shaped .backwriteIn trivial)
      (evenSpell_shaped .backwriteResume trivial) backwriteEdge_shaped i e ℓ h
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_shaped ?_ e ℓ h
    rcases List.mem_append.mp hsource with hg | hf
    · unfold Tile.Construction.Prefix.Station.patchedGuidePiece at hg
      obtain ⟨⟨q1, t1⟩, hm1, he⟩ := List.mem_map.mp hg
      cases he
      exact Tile.Construction.Prefix.PrefixeTypedEven.firstGuide_even s b _
          (Tile.Construction.Prefix.PrefixeTypedEven.guide_even _ _ hm1)
    · rw [List.mem_singleton] at hf
      cases hf
      exact Tile.Construction.Prefix.PrefixeTypedEven.fork_even s b

/-- **Every face label of the typed even station family is shaped.** -/
theorem station_shaped (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (h : t e = some ℓ) : Shaped ℓ := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_shaped i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem lastChar_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) :
    lastChar (label j ℓ) = some (digit j) := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_ne_rbracket {j : Fin 4} (hj : j ≠ 0) : digit j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_injective {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) (h : digit j = digit j') :
    j = j' := by
  fin_cases j <;> fin_cases j'
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hj' | exact absurd h (by decide)

/-- **Two framed closed source labels agree only in the same frame with the same label.** -/
theorem label_eq_of_closed {j j' : Fin 4} {ℓ ℓ' : String} (hℓ : Closed ℓ) (hℓ' : Closed ℓ')
    (h : label j ℓ = label j' ℓ') : j = j' ∧ ℓ = ℓ' := by
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  have hℓ0' : lastChar ℓ' = some ']' := hℓ'
  by_cases hjj : j = j'
  · subst hjj
    exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst hj
      have hj' : j' ≠ 0 := fun h0 => hjj h0.symm
      rw [Tile.Construction.Frames.Frozen.label_zero] at h
      have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
      exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
    · by_cases hj' : j' = 0
      · subst hj'
        rw [Tile.Construction.Frames.Frozen.label_zero] at h
        have h1 : lastChar ℓ' = some (digit j) := by rw [← h, lastChar_label hj]
        exact digit_ne_rbracket hj (Option.some.inj (h1.symm.trans hℓ0'))
      · have h1 : some (digit j) = some (digit j') := by
          rw [← lastChar_label hj, ← lastChar_label hj', h]
        exact hjj (digit_injective hj hj' (Option.some.inj h1))

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ entsT p b w, inOK p b en = true ∧ ∀ e, FaceF (entsT p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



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

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Seed.MacroSeedLane
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedLane

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Tile3)

open Tile.Construction.Seed.Columns (Entry Templates seedManifest mem_seedManifest cellPos)

open Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.MacroSeedCensus (rho laneX laneY lanePath trunk seedRel)

open Tile.Construction.Seed.LaneVacant (resCol resEnd ResCell NeighbourResidue)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz vec)

open Tile.Construction.Model.ServiceInstallLayout (rotSide)

open Tile.Construction.Model.Scale (Pt)

theorem laneY_eq (n : ℕ) : laneY n = Tile.Construction.Model.Repr.halfScale n + 58 := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  have ha : (Tile.Construction.Model.Scale.radiusR5 n : ℤ) = 17 *
      Tile.Construction.Chain.RetentionHome.hz n + 57 := by
    have := (Tile.Construction.Model.Scale.scaleR5_closed_form n).1
    unfold Tile.Construction.Chain.RetentionHome.hz; omega
  unfold laneY; omega

theorem laneX_eq (n : ℕ) : laneX n = -(32 * Lz n) - 58 := by
  unfold laneX Lz; ring

theorem half_ge (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n :=
  Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

variable {SL : Type} [DecidableEq SL]

open Tile.Construction.Model.ServiceInstallLayout (slice Payload)

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane

open Tile.Construction.Model.Witness (R5CodeData)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Seed.MacroSeedLane



end

-- source: Tile.Construction.Seed.MacroSeedProgram
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedProgram

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Seed.MacroSeedDecode (placeR5 SeedCentreCensus)

open Tile.Construction.Seed.MacroSeedCensus (seedRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_bounds)

open Tile.Construction.Seed.MacroSeedLane

open Tile.Construction.Model.ServiceInstallLayout (slice)

theorem position_posCode (p : Position 3) (t : ℕ) :
    (⟨posCode p, t⟩ : SeedPlacementCode).position 3 = p := by
  funext i
  fin_cases i <;> rfl

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Seed.MacroSeedProgram



end

-- source: Tile.Construction.Seed.MacroSeedValid
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedValid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed Tile.Simulation

open Tile.Construction.Seed.Columns (Entry physics dirOf dirIndex opp dx dy dz decodePort seedManifest mem_seedManifest cellPos colCell colTemplate)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile Reach)

open Tile.Construction.Seed.MacroSeedCensus (pos rho trunk lanePath laneX laneY)

open Tile.Construction.Seed.MacroSeedLane (resOrigin laneY_eq laneX_eq half_ge Lz_nonneg)

open Tile.Construction.Seed.MacroSeedProgram (seedRelM r5SeedList r5Program posCode position_posCode centreRel)

open Tile.Construction.Seed.MacroSeedDecode (placeR5)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_checks branchTemplates_bounds headEntry head_mem)

open Tile.Construction.Chain.RetentionHome (Lz)

theorem pos_ext {a b c a' b' c' : ℤ} (ha : a = a') (hb : b = b') (hc : c = c') :
    pos a b c = pos a' b' c' := by
  subst ha hb hc; rfl

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2

theorem centreRel_eq : centreRel = pos 0 0 (-14) := by
  funext i; fin_cases i <;> rfl

theorem step_eq {k : ℕ} (hk : k < 6) (x y z : ℤ) :
    Position.translate (dirOf k).step (pos x y z) = pos (x + dx k) (y + dy k) (z + dz k) := by
  rw [Tile.Construction.Seed.Columns.step_dirOf hk]
  funext i
  fin_cases i <;> simp [Position.translate, Tile.Construction.Seed.Columns.pos] <;> ring

theorem step0 (x y z : ℤ) : Position.translate (dirOf 0).step (pos x y z) = pos (x - 1) y z := by
  rw [step_eq (by norm_num)]; exact pos_ext (by show x + -1 = x - 1; ring) (add_zero y) (add_zero z)

theorem step1 (x y z : ℤ) : Position.translate (dirOf 1).step (pos x y z) = pos (x + 1) y z := by
  rw [step_eq (by norm_num)]; exact pos_ext rfl (add_zero y) (add_zero z)

theorem step2 (x y z : ℤ) : Position.translate (dirOf 2).step (pos x y z) = pos x (y - 1) z := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) (by show y + -1 = y - 1; ring) (add_zero z)

theorem step3 (x y z : ℤ) : Position.translate (dirOf 3).step (pos x y z) = pos x (y + 1) z := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) rfl (add_zero z)

theorem step4 (x y z : ℤ) : Position.translate (dirOf 4).step (pos x y z) = pos x y (z - 1) := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) (add_zero y) (by show z + -1 = z - 1; ring)

theorem step5 (x y z : ℤ) : Position.translate (dirOf 5).step (pos x y z) = pos x y (z + 1) := by
  rw [step_eq (by norm_num)]; exact pos_ext (add_zero x) (add_zero y) rfl

theorem rho_eq (k : Fin 4) (p : Position 3) : rho k p = (qt k).rotatePosition p := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem rho_zero (p : Position 3) : rho 0 p = p := by
  funext i; fin_cases i <;> rfl

theorem rho_injective (k : Fin 4) : Function.Injective (rho k) := by
  intro p q h
  rw [rho_eq, rho_eq] at h
  exact (qt k).rotatePosition_injective h

theorem rotate_axis (q : QuarterTurn) (z : ℤ) : q.rotatePosition (pos 0 0 z) = pos 0 0 z := by
  cases q <;> funext i <;> fin_cases i <;> simp [QuarterTurn.rotatePosition]

theorem placeR5_eq_translate (n : ℕ) (y₀ : Position 2) (r : Position 3) :
    placeR5 n y₀ r = Position.translate (vOff n y₀) r := by
  funext i
  simp only [vOff, placeR5, Position.translate_apply, Pi.zero_apply, add_zero]
  ring

theorem placeR5_injective (n : ℕ) (y₀ : Position 2) : Function.Injective (placeR5 n y₀) := by
  intro p q h
  rw [placeR5_eq_translate, placeR5_eq_translate] at h
  exact add_left_cancel h

theorem move_eq (n : ℕ) (y₀ : Position 2) (k : Fin 4) (p : Position 3) :
    move (qt k) (vOff n y₀) p = placeR5 n y₀ (rho k p) := by
  rw [placeR5_eq_translate, rho_eq]; rfl

theorem move_zero_eq (n : ℕ) (y₀ : Position 2) (p : Position 3) :
    move .zero (vOff n y₀) p = placeR5 n y₀ p := by
  rw [show QuarterTurn.zero = qt 0 from rfl, move_eq, rho_zero]

theorem centreM_pos (mask : Fin 4 → Bool) :
    (centreM mask).map SeedCell.position = centreRel :: trunk := by
  simp only [centreM, List.map_cons, List.map_map]; rfl

theorem laneM_pos (n : ℕ) : (laneM n).map SeedCell.position = lanePath n := by
  simp only [laneM, lanePath, List.map_append, List.map_map]; rfl

theorem pieceM_pos (n : ℕ) (w : List Bool) :
    (pieceM n w).map SeedCell.position = lanePath n ++ resPos n w := by
  simp only [pieceM, List.map_append, laneM_pos]

theorem movedM_pos {α β : Type} [DecidableEq α] [DecidableEq β] (k : QuarterTurn)
    (v : Position 3) (f : α → β) (M : Manifest 3 α) :
    (movedM k v f M).map SeedCell.position = (M.map SeedCell.position).map (move k v) := by
  simp only [movedM, List.map_map]; rfl

theorem mem_lanePath {n : ℕ} {q : Position 3} (hq : q ∈ lanePath n) :
    (∃ j : ℕ, (j : ℤ) < laneY n ∧ q = pos 0 ((j : ℤ) + 1) (-32)) ∨
    (∃ j : ℕ, (j : ℤ) < -laneX n ∧ q = pos (-((j : ℤ) + 1)) (laneY n) (-32)) ∨
    (∃ j : ℕ, j < 38 ∧ q = pos (laneX n) (laneY n) (-31 + (j : ℤ))) := by
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact Or.inr (Or.inr ⟨j, List.mem_range.mp hj, rfl⟩)

theorem res_coords {n : ℕ} {w : List Bool} {q : Position 3} (hq : q ∈ resPos n w) :
    ∃ i < w.length, ∃ e ∈ colTemplate branchTemplates w i,
      q 0 = -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) ∧
        q 1 = Tile.Construction.Model.Repr.halfScale n + 97 + e.y ∧ q 2 = e.z := by
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  refine ⟨i, hi, e, he, ?_, ?_, ?_⟩ <;>
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]

theorem laneY_pos (n : ℕ) : 58 ≤ laneY n := by
  have := half_ge n; have := Lz_nonneg n; rw [laneY_eq]; omega

theorem laneX_neg (n : ℕ) : laneX n ≤ -58 := by
  have := Lz_nonneg n; rw [laneX_eq]; omega

/-- **The side-`S` cells lie in the quadrant `x ≤ 0 < y`.** -/
theorem side0 (n : ℕ) {w : List Bool} (hlen : w.length =
    Tile.Construction.Model.Scale.wordLengthR5 n)
    {q : Position 3} (hq : q ∈ lanePath n ++ resPos n w) : q 0 ≤ 0 ∧ 1 ≤ q 1 := by
  have hY := laneY_pos n
  have hX := laneX_neg n
  rcases List.mem_append.mp hq with hq | hq
  · rcases mem_lanePath hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      simp [Tile.Construction.Seed.MacroSeedCensus.pos] <;> omega
  · obtain ⟨i, hi, e, he, h0, h1, -⟩ := res_coords hq
    have hb := branchTemplates_bounds _ _ _ e he
    have hLw : (w.length : ℤ) = Lz n := by rw [hlen]; rfl
    have hi' : (i : ℤ) + 1 ≤ Lz n := by omega
    have hw := half_ge n
    have hL := Lz_nonneg n
    rw [h0, h1]
    omega

theorem lanePath_nodup (n : ℕ) : (lanePath n).Nodup := by
  unfold lanePath
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).1; omega
  · rintro a ha b hb rfl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    have := (pos_inj h).1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rintro a ha b hb rfl
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha <;>
      have := (pos_inj h).2.2 <;> omega

/-- **The side-`S` positions are distinct**: lane segments, the residue columns, and the
riser against the residue (they meet in `(x, y)` only at the head, at `z = 7`). -/
theorem side_nodup (n : ℕ) (w : List Bool) :
    (lanePath n ++ resPos n w).Nodup := by
  rw [List.nodup_append]
  refine ⟨lanePath_nodup n,
    Tile.Construction.Seed.Columns.seedManifest_position_nodup branchTemplates_checks (resOrigin n)
        w, ?_⟩
  rintro a ha b hb rfl
  obtain ⟨i, hi, e, he, h0, h1, h2⟩ := res_coords hb
  have hbd := branchTemplates_bounds _ _ _ e he
  rcases mem_lanePath ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h0 h1 h2
    rw [laneX_eq] at h0
    rw [laneY_eq] at h1
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hx : e.x = -41 := by push_cast at h0; omega
      have hy : e.y = -39 := by omega
      have hhe := hbd.2.2.2.2.2.2.2 hx hy
      subst hhe
      simp [headEntry] at h2
      omega
    · have hlo := Tile.Construction.Seed.Columns.colTemplate_lo branchTemplates_checks w
        (by omega : i ≠ 0) e he
      have : (32 : ℤ) * i ≥ 32 := by exact_mod_cast (by omega : 32 * i ≥ 32)
      omega

theorem quad_rho (k : Fin 4) {q : Position 3} (h0 : q 0 ≤ 0) (h1 : 1 ≤ q 1) :
    Quad k (rho k q) := by
  fin_cases k <;> simp [Quad, rho] <;> omega

theorem quad_disj {k k' : Fin 4} (h : k ≠ k') {p : Position 3} (hk : Quad k p)
    (hk' : Quad k' p) : False := by
  fin_cases k <;> fin_cases k' <;> simp [Quad] at h hk hk' <;> omega

theorem quad_axis {k : Fin 4} {p : Position 3} (hk : Quad k p) (h0 : p 0 = 0) (h1 : p 1 = 0) :
    False := by
  fin_cases k <;> simp [Quad] at hk <;> omega

theorem seedRelM_eq (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool) :
    seedRelM n words mask = trunk ++ sides n words mask := rfl

theorem mem_sides {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) {r : Position 3}
    (hr : r ∈ sides n words mask) : ∃ k, mask k = true ∧ Quad k r := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
  by_cases hm : mask k = true
  · rw [if_pos hm] at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    obtain ⟨h0, h1⟩ := side0 n (hlen k) hq
    exact ⟨k, hm, quad_rho k h0 h1⟩
  · rw [if_neg hm] at hk; simp at hk

theorem trunk_axis {r : Position 3} (hr : r ∈ trunk) : r 0 = 0 ∧ r 1 = 0 ∧ r 2 ≤ -15 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
  simp [Tile.Construction.Seed.MacroSeedCensus.pos]

/-- **The signed-frame cells are distinct**, for every `n`, mask and words of length `L`. -/
theorem rel_nodup (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (centreRel :: seedRelM n words mask).Nodup := by
  rw [seedRelM_eq, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · have := (trunk_axis h).2.2; rw [centreRel_eq] at this; simp at this
    · obtain ⟨k, -, hk⟩ := mem_sides hlen h
      rw [centreRel_eq] at hk
      exact quad_axis hk (by simp) (by simp)
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · split
      · exact (side_nodup n (words k)).map (rho_injective k)
      · exact List.nodup_nil
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange 4)
      intro k k' _ _ hkk
      simp only [Function.onFun]
      intro p hp hp'
      have hsplit : ∀ k'' : Fin 4, p ∈ (if mask k'' then (lanePath n ++ resPos n (words k'')).map
          (rho k'') else []) → Quad k'' p := by
        intro k'' h
        by_cases hm : mask k'' = true
        · rw [if_pos hm] at h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          obtain ⟨h0, h1⟩ := side0 n (hlen k'') hq
          exact quad_rho k'' h0 h1
        · rw [if_neg hm] at h; simp at h
      exact quad_disj hkk (hsplit k hp) (hsplit k' hp')
  · intro a ha b hb hab
    subst hab
    obtain ⟨h0, h1, -⟩ := trunk_axis ha
    obtain ⟨k, -, hk⟩ := mem_sides hlen hb
    exact quad_axis hk h0 h1

section Centre

variable (mask : Fin 4 → Bool) (hC : ((centreM mask).map SeedCell.position).Nodup)

include hC

end Centre

section Piece

variable (n : ℕ) (w : List Bool) (hP : ((pieceM n w).map SeedCell.position).Nodup)

include hP

omit hP in
/-- The branch head sits at `(Xb, Yb, 7)`, just above the riser top. -/
theorem head_pos : cellPos (resOrigin n) 0 headEntry = pos (laneX n) (laneY n) 7 := by
  funext i
  fin_cases i <;>
    simp [cellPos, resOrigin, Tile.Construction.Seed.Columns.pos,
        Tile.Construction.Seed.MacroSeedCensus.pos, headEntry, laneX_eq,
      laneY_eq] <;> ring

omit hP in
theorem head_mem_col : headEntry ∈ colTemplate branchTemplates w 0 := by
  show headEntry ∈ branchTemplates _ true _
  exact head_mem _ _

omit hP in
theorem w_ne_nil (hlen : w.length = Tile.Construction.Model.Scale.wordLengthR5 n) : w ≠ [] := by
  intro h
  rw [h] at hlen
  simp [Tile.Construction.Model.Scale.wordLengthR5, Tile.Construction.Model.Scale.wordLength]
      at hlen

end Piece

section Platform

variable {L : Type} [DecidableEq L]

variable (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
  (words : Fin 4 → List Bool)

/-- **The emitted positions are the placed `SEEDC` and `seedRelM` cells**, in order. -/
theorem fullM_pos :
    (fullM ι n y₀ mask words).map SeedCell.position =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
  rw [seedRelM_eq, ← List.cons_append, fullM, List.map_append, List.map_append, movedM_pos,
    centreM_pos, List.map_flatMap, List.map_flatMap]
  congr 1
  · exact List.map_congr_left (fun p _ => move_zero_eq n y₀ p)
  · congr 1
    funext k
    by_cases hm : mask k = true
    · rw [if_pos hm, if_pos hm, movedM_pos, pieceM_pos, List.map_map]
      exact List.map_congr_left (fun p _ => move_eq n y₀ k p)
    · rw [if_neg hm, if_neg hm]; rfl

variable {ι n y₀ mask words}

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)

include hlen

theorem fullM_nodup : ((fullM ι n y₀ mask words).map SeedCell.position).Nodup := by
  rw [fullM_pos]
  exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)

omit [DecidableEq L] hlen in
theorem mem_fullM_centre {c : SeedCell 3 ℕ} (hc : c ∈ centreM mask) :
    moveCell .zero (vOff n y₀) (ι ∘ sideLabel 0) c ∈ fullM ι n y₀ mask words :=
  List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

omit [DecidableEq L] hlen in
theorem mem_fullM_side {k : Fin 4} (hm : mask k = true) {c : SeedCell 3 ℕ}
    (hc : c ∈ pieceM n (words k)) :
    moveCell (qt k) (vOff n y₀) (ι ∘ sideLabel k) c ∈ fullM ι n y₀ mask words :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k, List.mem_finRange k, by rw [if_pos hm]; exact List.mem_map.mpr ⟨c, hc, rfl⟩⟩)

end Platform

theorem rotateDirection_zero (d : Direction 3) : QuarterTurn.zero.rotateDirection d = d := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> rfl

theorem rotateTile_zero {α : Type} (t : TileType 3 α) : rotateTile .zero t = t := by
  funext d
  simp only [rotateTile]
  rw [show QuarterTurn.zero.inverse = .zero from rfl, rotateDirection_zero]

section Hub

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

variable {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}

end Hub

section Connect

variable {L : Type} [DecidableEq L] {G : GluePhysics L}
  {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hglue : ∀ a, 0 < G.strength (ι a))

include hlen hglue

end Connect

section Program

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

theorem tidOf_some (index : PlatformTileIndex platform) {t : PhysicalTile 3 L}
    (h : t ∈ platform.tileSet) : tidOf index (some t) = (index.idOf t h : ℕ) := by
  simp only [tidOf, dif_pos h]

variable {index : PlatformTileIndex platform} {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2}
  {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}

theorem r5ValidProgram_seed (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).seed =
      (centreRel :: seedRelM n words mask).map
        (fun r => (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
          SeedPlacementCode)) := by
  simp only [r5ValidProgram, r5Program, r5SeedList, List.map_cons]

/-- Every emitted tile is a platform tile, from the key-level stock hypotheses. -/
theorem fullM_tiles
    (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
      mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet) :
    ∀ c ∈ fullM ι n y₀ mask words, c.tile ∈ platform.tileSet := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    change mapTile _ (rotateTile .zero c0.tile) ∈ _
    rw [rotateTile_zero]
    apply hstockC
    rcases List.mem_cons.mp hc0 with rfl | hc0
    · simp [centreTiles]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
      unfold trunkT
      split <;> simp [centreTiles]
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      apply hstockS k hm
      rcases List.mem_append.mp hc0 with hc0 | hc0
      · left
        rcases List.mem_append.mp hc0 with hc0 | hc0
        · rcases List.mem_append.mp hc0 with hc0 | hc0
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [northCell, northT]; split <;> simp [laneTiles]
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [westCell, westT]; split <;> simp [laneTiles]
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
          simp [riserCell, laneTiles]
      · right
        obtain ⟨i, -, e, he, rfl⟩ := mem_seedManifest.mp hc0
        exact Tile.Construction.Seed.Columns.tile_mem_tileSet he
    · rw [if_neg hm] at hk; simp at hk

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
  (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)

include hlen hstockC hstockS

theorem raw_fullM_placed {r : Position 3} (hr : r ∈ centreRel :: seedRelM n words mask) :
    ∃ t, (fullM ι n y₀ mask words).raw (placeR5 n y₀ r) = some t ∧ t ∈ platform.tileSet := by
  have hp : placeR5 n y₀ r ∈ (fullM ι n y₀ mask words).map SeedCell.position := by
    rw [fullM_pos]; exact List.mem_map_of_mem hr
  obtain ⟨c, hc, hcp⟩ := List.mem_map.mp hp
  refine ⟨c.tile, ?_, fullM_tiles hstockC hstockS c hc⟩
  rw [← hcp]
  exact Manifest.raw_apply_of_mem_of_position_nodup hc (fullM_nodup hlen)

/-- **The decoded program seed is the emitted manifest.** -/
theorem decodeSeed_eq_raw (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).decodeSeed index =
      (fullM ι n y₀ mask words).raw := by
  set prog := r5ValidProgram scalePred decoder index ι n y₀ mask words
  have hseed := r5ValidProgram_seed (index := index) (ι := ι) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) scalePred decoder
  have hpos : prog.seed.map (fun e => e.position 3) =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
    rw [hseed, List.map_map]
    exact List.map_congr_left (fun r _ => position_posCode _ _)
  have hnd : (prog.seed.map fun e => e.position 3).Nodup := by
    rw [hpos]; exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)
  funext p
  by_cases hp : p ∈ (fullM ι n y₀ mask words).map SeedCell.position
  · rw [fullM_pos] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, ht, htm⟩ := raw_fullM_placed hlen hstockC hstockS (y₀ := y₀) hr
    have hmem : (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
        SeedPlacementCode) ∈ prog.seed := by
      rw [hseed]; exact List.mem_map_of_mem hr
    have h := ProgramData.decodeSeed_eq_of_mem_of_nodup (index := index) hmem hnd
    rw [position_posCode] at h
    rw [h, ht]
    congr 1
    have hid : r5Tid index ι n y₀ mask words r = (index.idOf t htm : ℕ) := by
      unfold r5Tid; rw [ht, tidOf_some index htm]
    rw [hid, index.decodeTileId_of_lt (index.idOf t htm).isLt]
    simp
  · rw [Manifest.raw_apply_none_of_not_mem_position _ _ hp]
    cases hdec : prog.decodeSeed index p with
    | none => rfl
    | some τ =>
        exfalso
        obtain ⟨entry, hmem, hep, -⟩ := ProgramData.decodeSeed_eq_some hdec
        apply hp
        rw [fullM_pos, ← hpos, ← hep]
        exact List.mem_map_of_mem hmem

end Program

end Tile.Construction.Seed.MacroSeedValid



end

-- source: Tile.Construction.Seed.RootedNative
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Simulation

section Presenter

variable {SL : Type} [DecidableEq SL]

end Presenter

section Exposure

open Tile.Checker.FiniteSeed

open Tile.Construction.Seed.Columns (Entry dirOf dirIndex decodePort seedManifest mem_seedManifest cellPos colCell colTemplate gateCell)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile raw_eq_some_mem raw_ne_none_of_mem)

open Tile.Construction.Seed.MacroSeedCensus (pos lanePath laneX laneY trunk)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (centreRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates headFix tdnTemplates headEntry)

open Tile.Construction.Seed.MacroSeedValid

theorem headFix_cellPos (o : Position 3) (i : ℕ) (e : Entry) :
    cellPos o i (headFix e) = cellPos o i e := by
  unfold headFix; split <;> rfl

theorem headFix_code (e : Entry) {k : ℕ}
    (hk : ¬ (e.x = -41 ∧ e.y = -39 ∧ e.z = 7 ∧ k = 4)) : (headFix e).code k = e.code k := by
  unfold headFix
  split
  · rename_i h
    have hk4 : k ≠ 4 := fun h4 => hk ⟨h.1, h.2.1, h.2.2, h4⟩
    rcases k with _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hk4
    · rfl
  · rfl

/-- `headFix` keeps every coordinate, so the branch and TDN₁₂ manifests occupy the same
cells. -/
theorem branch_positions (o : Position 3) (w : List Bool) :
    (seedManifest branchTemplates o w).map SeedCell.position =
      (seedManifest tdnTemplates o w).map SeedCell.position := by
  unfold seedManifest Tile.Construction.Seed.Columns.column
  rw [List.map_flatMap, List.map_flatMap]
  congr 1
  funext i
  rw [List.map_map, List.map_map]
  show ((tdnTemplates _ _ _).map headFix).map _ = _
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  exact headFix_cellPos o i e

/-- **Residue closure.**  A nonblank face of a residue cell points at a residue cell,
or is the gate's `zp` port face (label `portCode`), or is the head's `zm` face (pointing at
the riser top `(Xb, Yb, 6)`). -/
theorem res_closed (n : ℕ) (w : List Bool) (hw : w ≠ []) {c : SeedCell 3 ℕ}
    (hc : c ∈ resM n w) {d : Direction 3} {a : ℕ} (ha : c.tile d = some a) :
    Position.translate d.step c.position ∈ resPos n w ∨
      (d = dirOf 5 ∧ a = Tile.Construction.Seed.ColumnsTdn.portCode) ∨
      Position.translate d.step c.position = pos (laneX n) (laneY n) 6 := by
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  have he' : e ∈ (colTemplate tdnTemplates w i).map headFix := he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he'
  change Position.translate d.step (cellPos (resOrigin n) i (headFix e0)) ∈ _ ∨ _ ∨
    Position.translate d.step (cellPos (resOrigin n) i (headFix e0)) = _
  rw [headFix_cellPos]
  obtain ⟨k, hk_def⟩ : ∃ k, k = dirIndex d := ⟨_, rfl⟩
  have hk : k < 6 := hk_def ▸ Tile.Construction.Seed.Columns.dirIndex_lt d
  have hdk : d = dirOf k := hk_def ▸ (Tile.Construction.Seed.Columns.dirOf_dirIndex d).symm
  by_cases hh : e0.x = -41 ∧ e0.y = -39 ∧ e0.z = 7 ∧ k = 4
  · right; right
    obtain ⟨hx, hy, hz, h4⟩ := hh
    have hi0 : i = 0 := by
      by_contra hne
      have := Tile.Construction.Seed.Columns.colTemplate_lo
          Tile.Construction.Seed.ColumnsTdn.templates_checks w hne e0 he0
      omega
    subst hi0
    rw [hdk, h4, Tile.Construction.Seed.Columns.translate_step_cellPos' (by norm_num)]
    funext j
    fin_cases j <;>
      simp [resOrigin, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos, hx, hy, hz,
        Tile.Construction.Seed.MacroSeedLane.laneX_eq,
            Tile.Construction.Seed.MacroSeedLane.laneY_eq, Tile.Construction.Seed.Columns.dx,
            Tile.Construction.Seed.Columns.dy,
        Tile.Construction.Seed.Columns.dz] <;> ring
  · have hcode : (headFix e0).code k = e0.code k := headFix_code e0 hh
    have ha0 : e0.tile d = some a := by
      change decodePort ((headFix e0).code (dirIndex d)) = some a at ha
      rw [← hk_def, hcode] at ha
      change decodePort (e0.code (dirIndex d)) = some a
      rw [← hk_def]
      exact ha
    have hraw := Tile.Construction.Seed.Columns.raw_cellPos
        Tile.Construction.Seed.ColumnsTdn.templates_checks (resOrigin n) w hi he0
    by_cases hocc : (seedManifest tdnTemplates (resOrigin n) w).raw
        (Position.translate d.step (cellPos (resOrigin n) i e0)) = none
    · obtain ⟨hg, hd5⟩ := Tile.Construction.Seed.Columns.seedManifest_exposed
        Tile.Construction.Seed.ColumnsTdn.templates_checks
        (resOrigin n) w Tile.Construction.Seed.ColumnsTdn.templates_exposed hraw ha0 hocc
      right; left
      refine ⟨hd5, ?_⟩
      obtain ⟨t, ht, ht5⟩ := Tile.Construction.Seed.Columns.seedManifest_gate
          Tile.Construction.Seed.ColumnsTdn.templates_checks
        (resOrigin n) w Tile.Construction.Seed.ColumnsTdn.templates_exposed hw
      rw [← hg, hraw] at ht
      have hte : e0.tile = t := Option.some.inj ht
      rw [← hte, ← hd5, ha0] at ht5
      exact Option.some.inj ht5
    · left
      have hmem : Position.translate d.step (cellPos (resOrigin n) i e0) ∈
          (seedManifest tdnTemplates (resOrigin n) w).map SeedCell.position := by
        by_contra hnot
        exact hocc (Manifest.raw_apply_none_of_not_mem_position _ _ hnot)
      change _ ∈ (seedManifest branchTemplates (resOrigin n) w).map SeedCell.position
      rw [branch_positions]
      exact hmem

theorem north_mem {n j : ℕ} (hj : (j : ℤ) < laneY n) :
    pos 0 ((j : ℤ) + 1) (-32) ∈ lanePath n :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩))

theorem west_mem {n j : ℕ} (hj : (j : ℤ) < -laneX n) :
    pos (-((j : ℤ) + 1)) (laneY n) (-32) ∈ lanePath n :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩))

theorem riser_mem {n j : ℕ} (hj : j < 38) :
    pos (laneX n) (laneY n) (-31 + (j : ℤ)) ∈ lanePath n :=
  List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-- **Lane closure.**  A nonblank face of a lane cell points at a lane cell, at the hub
`(0, 0, -32)`, or (riser top) at the branch head `(Xb, Yb, 7)`. -/
theorem lane_closed (n : ℕ) {c : SeedCell 3 ℕ} (hc : c ∈ laneM n) {d : Direction 3} {a : ℕ}
    (ha : c.tile d = some a) :
    Position.translate d.step c.position ∈ lanePath n ∨
      Position.translate d.step c.position = pos 0 0 (-32) ∨
      Position.translate d.step c.position = pos (laneX n) (laneY n) 7 := by
  have hY := laneY_pos n
  have hX := laneX_neg n
  obtain ⟨k, hk_def⟩ : ∃ k, k = dirIndex d := ⟨_, rfl⟩
  have hk : k < 6 := hk_def ▸ Tile.Construction.Seed.Columns.dirIndex_lt d
  have hdk : d = dirOf k := hk_def ▸ (Tile.Construction.Seed.Columns.dirOf_dirIndex d).symm
  have hcode : ∀ e : Entry, c.tile = e.tile → decodePort (e.code k) = some a := by
    intro e he
    rw [he] at ha
    change decodePort (e.code (dirIndex d)) = some a at ha
    rw [← hk_def] at ha
    exact ha
  unfold laneM at hc
  rw [hdk]
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j, hj, hcj⟩ := List.mem_map.mp hc
      have hj' : (j : ℤ) < laneY n := by have := List.mem_range.mp hj; omega
      have hpos : c.position = pos 0 ((j : ℤ) + 1) (-32) := by subst hcj; rfl
      have h := hcode (northT n j) (by subst hcj; rfl)
      rw [hpos]
      unfold northT at h
      split_ifs at h with hturn
      · interval_cases k <;> simp [turnE, cE, Entry.code, decodePort] at h
        · left; rw [step0]
          have := west_mem (n := n) (j := 0) (by omega)
          convert this using 1; exact pos_ext (by norm_num) (by omega) rfl
        · rw [step2]
          rcases j with _ | j
          · right; left; exact pos_ext rfl (by norm_num) rfl
          · left
            have := north_mem (n := n) (j := j) (by push_cast at hj'; omega)
            convert this using 1; exact pos_ext rfl (by push_cast; ring) rfl
      · interval_cases k <;> simp [northE, cE, Entry.code, decodePort] at h
        · rw [step2]
          rcases j with _ | j
          · right; left; exact pos_ext rfl (by norm_num) rfl
          · left
            have := north_mem (n := n) (j := j) (by push_cast at hj'; omega)
            convert this using 1; exact pos_ext rfl (by push_cast; ring) rfl
        · left; rw [step3]
          have := north_mem (n := n) (j := j + 1) (by push_cast; omega)
          convert this using 1; exact pos_ext rfl (by push_cast; ring) rfl
    · obtain ⟨j, hj, hcj⟩ := List.mem_map.mp hc
      have hj' : (j : ℤ) < -laneX n := by have := List.mem_range.mp hj; omega
      have hpos : c.position = pos (-((j : ℤ) + 1)) (laneY n) (-32) := by subst hcj; rfl
      have h := hcode (westT n j) (by subst hcj; rfl)
      rw [hpos]
      unfold westT at h
      split_ifs at h with hcorner
      · interval_cases k <;> simp [cornerE, cE, Entry.code, decodePort] at h
        · left; rw [step1]
          rcases j with _ | j
          · obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, (j0 : ℤ) + 1 = laneY n :=
              ⟨(laneY n - 1).toNat, by omega⟩
            have := north_mem (n := n) (j := j0) (by omega)
            convert this using 1; exact pos_ext (by norm_num) (by omega) rfl
          · have := west_mem (n := n) (j := j) (by push_cast at hj'; omega)
            convert this using 1; exact pos_ext (by push_cast; ring) rfl rfl
        · left; rw [step5]
          have := riser_mem (n := n) (j := 0) (by norm_num)
          convert this using 1; exact pos_ext (by omega) rfl (by norm_num)
      · interval_cases k <;> simp [westE, cE, Entry.code, decodePort] at h
        · left; rw [step0]
          have := west_mem (n := n) (j := j + 1) (by push_cast; omega)
          convert this using 1; exact pos_ext (by push_cast; ring) rfl rfl
        · left; rw [step1]
          rcases j with _ | j
          · obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, (j0 : ℤ) + 1 = laneY n :=
              ⟨(laneY n - 1).toNat, by omega⟩
            have := north_mem (n := n) (j := j0) (by omega)
            convert this using 1; exact pos_ext (by norm_num) (by omega) rfl
          · have := west_mem (n := n) (j := j) (by push_cast at hj'; omega)
            convert this using 1; exact pos_ext (by push_cast; ring) rfl rfl
  · obtain ⟨j, hj, hcj⟩ := List.mem_map.mp hc
    have hj' : j < 38 := List.mem_range.mp hj
    have hpos : c.position = pos (laneX n) (laneY n) (-31 + (j : ℤ)) := by subst hcj; rfl
    have h := hcode riserE (by subst hcj; rfl)
    rw [hpos]
    interval_cases k <;> simp [riserE, cE, Entry.code, decodePort] at h
    · left; rw [step4]
      rcases j with _ | j
      · obtain ⟨j1, hj1⟩ : ∃ j1 : ℕ, (j1 : ℤ) + 1 = -laneX n :=
          ⟨(-laneX n - 1).toNat, by omega⟩
        have := west_mem (n := n) (j := j1) (by omega)
        convert this using 1; exact pos_ext (by omega) rfl (by norm_num)
      · have := riser_mem (n := n) (j := j) (by omega)
        convert this using 1; exact pos_ext rfl rfl (by push_cast; ring)
    · rw [step5]
      by_cases htop : j = 37
      · subst htop; right; right; exact pos_ext rfl rfl (by norm_num)
      · left
        have := riser_mem (n := n) (j := j + 1) (by omega)
        convert this using 1; exact pos_ext rfl rfl (by push_cast; ring)

theorem trunk_mem {j : ℕ} (hj : j < 18) : pos 0 0 (-15 - (j : ℤ)) ∈ trunk :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

/-- **Centre closure.**  A nonblank face of a centre cell points at a centre cell, or is a
hub child face toward an active side `k`, pointing at that side's first lane cell. -/
theorem centre_closed (mask : Fin 4 → Bool) {c : SeedCell 3 ℕ} (hc : c ∈ centreM mask)
    {d : Direction 3} {a : ℕ} (ha : c.tile d = some a) :
    Position.translate d.step c.position ∈ centreRel :: trunk ∨
      ∃ k : Fin 4, mask k = true ∧
        Position.translate d.step c.position = (qt k).rotatePosition (pos 0 1 (-32)) := by
  obtain ⟨k, hk_def⟩ : ∃ k, k = dirIndex d := ⟨_, rfl⟩
  have hk : k < 6 := hk_def ▸ Tile.Construction.Seed.Columns.dirIndex_lt d
  have hdk : d = dirOf k := hk_def ▸ (Tile.Construction.Seed.Columns.dirOf_dirIndex d).symm
  have hcode : ∀ e : Entry, c.tile = e.tile → decodePort (e.code k) = some a := by
    intro e he
    rw [he] at ha
    change decodePort (e.code (dirIndex d)) = some a at ha
    rw [← hk_def] at ha
    exact ha
  rw [hdk]
  rcases List.mem_cons.mp hc with hcs | hc
  · have hpos : c.position = pos 0 0 (-14) := by subst hcs; exact centreRel_eq
    have h := hcode seedcE (by subst hcs; rfl)
    rw [hpos]
    interval_cases k <;> simp [seedcE, cE, Entry.code, decodePort] at h
    left; rw [step4]
    apply List.mem_cons_of_mem
    have := trunk_mem (j := 0) (by norm_num)
    convert this using 1; exact pos_ext rfl rfl (by norm_num)
  · obtain ⟨j, hj, hcj⟩ := List.mem_map.mp hc
    have hj' : j < 18 := List.mem_range.mp hj
    have hpos : c.position = pos 0 0 (-15 - (j : ℤ)) := by subst hcj; rfl
    have h := hcode (trunkT mask j) (by subst hcj; rfl)
    rw [hpos]
    unfold trunkT at h
    split_ifs at h with h17
    · subst h17
      interval_cases k
      · right; refine ⟨1, ?_, ?_⟩
        · by_contra hm; simp [hubE, cE, Entry.code, decodePort, hm] at h
        · rw [step0]; funext i; fin_cases i <;> simp [QuarterTurn.rotatePosition, qt, pos]
      · right; refine ⟨3, ?_, ?_⟩
        · by_contra hm; simp [hubE, cE, Entry.code, decodePort, hm] at h
        · rw [step1]; funext i; fin_cases i <;> simp [QuarterTurn.rotatePosition, qt, pos]
      · right; refine ⟨2, ?_, ?_⟩
        · by_contra hm; simp [hubE, cE, Entry.code, decodePort, hm] at h
        · rw [step2]; funext i; fin_cases i <;> simp [QuarterTurn.rotatePosition, qt, pos]
      · right; refine ⟨0, ?_, ?_⟩
        · by_contra hm; simp [hubE, cE, Entry.code, decodePort, hm] at h
        · rw [step3]; funext i; fin_cases i <;> simp [QuarterTurn.rotatePosition, qt, pos]
      · exfalso; simp [hubE, cE, Entry.code, decodePort] at h
      · left; rw [step5]
        apply List.mem_cons_of_mem
        have := trunk_mem (j := 16) (by norm_num)
        convert this using 1; exact pos_ext rfl rfl (by norm_num)
    · interval_cases k <;> simp [trunkE, cE, Entry.code, decodePort] at h
      · left; rw [step4]
        apply List.mem_cons_of_mem
        have := trunk_mem (j := j + 1) (by omega)
        convert this using 1; exact pos_ext rfl rfl (by push_cast; ring)
      · left; rw [step5]
        rcases j with _ | j
        · have he : pos 0 0 (-15 - ((0 : ℕ) : ℤ) + 1) = centreRel := by
            rw [centreRel_eq]; exact pos_ext rfl rfl (by norm_num)
          rw [he]; exact List.mem_cons.mpr (Or.inl rfl)
        · apply List.mem_cons_of_mem
          have := trunk_mem (j := j) (by omega)
          convert this using 1; exact pos_ext rfl rfl (by push_cast; ring)

/-- The neighbour of a moved cell is the moved neighbour across the un-rotated face. -/
theorem move_neighbor (K : QuarterTurn) (v p : Position 3) (D : Direction 3) :
    Position.translate D.step (move K v p) =
      move K v (Position.translate (K.inverse.rotateDirection D).step p) := by
  unfold Tile.Construction.Seed.MacroSeedGlue.move
  rw [QuarterTurn.rotate_step, QuarterTurn.rotateDirection_inverse_right,
    Position.translate_commute]

/-- **Whole-seed exposure.**  In the emitted manifest, a nonblank face pointing at a
vacant cell is a `zp` face carrying `ι (portCode, k)` for a productive side `k`. -/
theorem fullM_exposed {L : Type} [DecidableEq L] (ι : ℕ × Fin 4 → L) {n : ℕ}
    {y₀ : Position 2} {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) {q : Position 3}
    {τ : TileType 3 (GluePort L)} (hq : (fullM ι n y₀ mask words).raw q = some τ)
    {D : Direction 3} {ℓ : L} (hD : τ D = some ℓ)
    (hv : (fullM ι n y₀ mask words).raw (Position.translate D.step q) = none) :
    D = dirOf 5 ∧ ∃ k : Fin 4, ℓ = ι (Tile.Construction.Seed.ColumnsTdn.portCode, k) := by
  obtain ⟨c, hc, rfl, rfl⟩ := raw_eq_some_mem hq
  have occ : ∀ c' ∈ fullM ι n y₀ mask words,
      (fullM ι n y₀ mask words).raw c'.position ≠ none := fun c' h => raw_ne_none_of_mem h
  have hubC : (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ) ∈
      centreM mask :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨17, List.mem_range.mpr (by norm_num), rfl⟩)
  have hubOcc : (fullM ι n y₀ mask words).raw (move .zero (vOff n y₀) (pos 0 0 (-32))) ≠
      none := by
    have h := occ _ (mem_fullM_centre (ι := ι) (words := words) (y₀ := y₀) (n := n) hubC)
    rwa [show (moveCell QuarterTurn.zero (vOff n y₀) (ι ∘ sideLabel 0)
        (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ)).position =
        move .zero (vOff n y₀) (pos 0 0 (-32)) from
      congrArg (move .zero (vOff n y₀)) (pos_ext rfl rfl (by norm_num))] at h
  have laneOcc : ∀ k : Fin 4, mask k = true →
      (fullM ι n y₀ mask words).raw (move (qt k) (vOff n y₀) (pos 0 1 (-32))) ≠ none := by
    intro k hm
    have hlanec : northCell n 0 ∈ pieceM n (words k) :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨0, List.mem_range.mpr (by have := laneY_pos n; omega), rfl⟩)))
    have h := occ _ (mem_fullM_side (ι := ι) (y₀ := y₀) hm hlanec)
    rwa [show (moveCell (qt k) (vOff n y₀) (ι ∘ sideLabel k) (northCell n 0)).position =
        move (qt k) (vOff n y₀) (pos 0 1 (-32)) from
      congrArg (move (qt k) (vOff n y₀)) (pos_ext rfl (by norm_num) rfl)] at h
  rcases List.mem_append.mp hc with hc | hc
  · exfalso
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    have hD' : (c0.tile (QuarterTurn.zero.inverse.rotateDirection D)).map
        (ι ∘ sideLabel 0) = some ℓ := hD
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp hD'
    rw [show (moveCell QuarterTurn.zero (vOff n y₀) (ι ∘ sideLabel 0) c0).position =
      move .zero (vOff n y₀) c0.position from rfl, move_neighbor] at hv
    rcases centre_closed mask hc0 ha with hm | ⟨k, hmk, he⟩
    · rw [← centreM_pos mask] at hm
      obtain ⟨c1, hc1, hpos⟩ := List.mem_map.mp hm
      apply occ _ (mem_fullM_centre (ι := ι) (words := words) (y₀ := y₀) (n := n) hc1)
      change (fullM ι n y₀ mask words).raw (move .zero (vOff n y₀) c1.position) = none
      rw [hpos]; exact hv
    · rw [he] at hv
      have hmv : move .zero (vOff n y₀) ((qt k).rotatePosition (pos 0 1 (-32))) =
          move (qt k) (vOff n y₀) (pos 0 1 (-32)) := by
        unfold Tile.Construction.Seed.MacroSeedGlue.move
        rw [QuarterTurn.rotatePosition_zero]
      rw [hmv] at hv
      exact laneOcc k hmk hv
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      have hD' : (c0.tile ((qt k).inverse.rotateDirection D)).map
          (ι ∘ sideLabel k) = some ℓ := hD
      obtain ⟨a, ha, hfa⟩ := Option.map_eq_some_iff.mp hD'
      rw [show (moveCell (qt k) (vOff n y₀) (ι ∘ sideLabel k) c0).position =
        move (qt k) (vOff n y₀) c0.position from rfl, move_neighbor] at hv
      have hw : words k ≠ [] := w_ne_nil n (words k) (hlen k)
      have occP : ∀ p ∈ (pieceM n (words k)).map SeedCell.position,
          (fullM ι n y₀ mask words).raw (move (qt k) (vOff n y₀) p) ≠ none := by
        intro p hp
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hp
        exact occ _ (mem_fullM_side (ι := ι) (y₀ := y₀) hm hc1)
      have hubP : (fullM ι n y₀ mask words).raw (move (qt k) (vOff n y₀) (pos 0 0 (-32))) ≠
          none := by
        have : move (qt k) (vOff n y₀) (pos 0 0 (-32)) =
            move .zero (vOff n y₀) (pos 0 0 (-32)) := by
          unfold Tile.Construction.Seed.MacroSeedGlue.move; rw [rotate_axis, rotate_axis]
        rw [this]; exact hubOcc
      rcases List.mem_append.mp hc0 with hl | hr
      · exfalso
        rcases lane_closed n hl ha with h1 | h2 | h3
        · exact occP _ (by rw [pieceM_pos]; exact List.mem_append_left _ h1) hv
        · rw [h2] at hv; exact hubP hv
        · have hhead : pos (laneX n) (laneY n) 7 ∈ resPos n (words k) := by
            rw [← head_pos n]
            exact List.mem_map.mpr ⟨colCell (resOrigin n) 0 headEntry,
              mem_seedManifest.mpr ⟨0, List.length_pos_iff.mpr hw, headEntry,
                head_mem_col _, rfl⟩, rfl⟩
          rw [h3] at hv
          exact occP _ (by rw [pieceM_pos]; exact List.mem_append_right _ hhead) hv
      · rcases res_closed n (words k) hw hr ha with h1 | ⟨h5, hport⟩ | h3
        · exact absurd hv (occP _ (by rw [pieceM_pos]; exact List.mem_append_right _ h1))
        · have hD5 : D = dirOf 5 := by
            have hDd : D = (qt k).rotateDirection ((qt k).inverse.rotateDirection D) :=
              (QuarterTurn.rotateDirection_inverse_right _ _).symm
            rw [hDd, h5]
            fin_cases k <;> rfl
          refine ⟨hD5, Tile.Construction.Seed.MacroSeedLane.sideIdx k, ?_⟩
          rw [← hfa, hport]
          simp [sideLabel, Tile.Construction.Seed.ColumnsTdn.portCode]
        · have hriser : pos (laneX n) (laneY n) 6 ∈ lanePath n := by
            have := riser_mem (n := n) (j := 37) (by norm_num)
            convert this using 1; exact pos_ext rfl rfl (by norm_num)
          rw [h3] at hv
          exact absurd hv (occP _ (by rw [pieceM_pos]; exact List.mem_append_left _ hriser))
    · rw [if_neg hm] at hk; simp at hk

end Exposure

section NativePorts

open Tile.Construction.Seed.MacroSeedValid

section SeedEq

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- **The native simulator's seed is the emitted manifest** (`decodeSeed_eq_raw`), with
the stock hypotheses supplied by the installed all-code bridges. -/
theorem native_seed_eq (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred
        decoder).simulator.seed
      = (fullM Tile.Construction.Seed.Inventory.runtimeLabel code.tiles.length
          (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).origin
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words
              hcode)).raw := by
  change (r5ValidProgram scalePred decoder Tile.Construction.Platform.TileNumbering.tileIndex
      Tile.Construction.Seed.Inventory.runtimeLabel
      code.tiles.length (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).origin
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)).decodeSeed
        Tile.Construction.Platform.TileNumbering.tileIndex = _
  exact decodeSeed_eq_raw ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
      hseed).words_length hcode)
    ((Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC_input
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)).mpr
      (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)))
    ((Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_stock_iff_generator
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)).mpr
      (Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_generator
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)))
    scalePred decoder

end SeedEq

/-- **`ExposedOnlyPorts` for the native seed**, every valid singleton code, scale and
decoder: a nonblank seed face at a seed-vacant cell is a `+z` face with a port label. -/
theorem native_exposedOnlyPorts (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    Tile.Construction.Seed.Ports.ExposedOnlyPorts
      (Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred
          decoder).simulator
      portP := by
  intro q e t hq ht ℓ hte
  rw [native_seed_eq] at hq ht
  have hback : Position.translate e.opposite.step (Position.translate e.step q) = q := by
    rw [Direction.step_opposite, Position.translate_neg]
  obtain ⟨h5, k, hk⟩ := fullM_exposed _
    ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words_length hcode) ht hte
    (by rw [hback]; exact hq)
  refine ⟨?_, k, hk⟩
  have h := congrArg Direction.opposite h5
  rw [Direction.opposite_opposite] at h
  rw [h]
  rfl

end NativePorts

section ItemTwo

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Census

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Census

end ItemTwo

end Tile.Construction.Seed.RootedNative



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

-- source: Tile.Construction.Prefix.ReaderCensus
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderCensus

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory (r5Inventory Fam)

open Tile.Construction.Family.AlphabetPresenter (NoZFace)

open Tile.Construction.Family.AlphabetPresenter.NP (Stem Sep)

section Race

open Tile.Construction.Race.Race55Source

end Race

section Ret

open Tile.Construction.Return.Source

end Ret

section Z10B

end Z10B

/-- The frame-`j` launch spelled by `Tile.Construction.Family.F0TaggedCore.render` is the target. -/
theorem render_tgt (j : Fin 4) :
    Tile.Construction.Family.F0TaggedCore.render
        ("c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]", j) = tgt j := by
  fin_cases j <;> decide

end Tile.Construction.Prefix.ReaderCensus



end

-- source: Tile.Construction.Orientation.SelectOccurrence
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOccurrence

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

namespace Occurrence

variable {D : Data}

/-- The predecessor accessor has no default at a noninitial occurrence. -/
theorem previous_at (o : Occurrence D) (h : o.index ≠ 0) :
    (D.slots o.row.b o.row.bp)[o.index - 1]? = some o.previous := by
  have hi : o.index - 1 < (D.slots o.row.b o.row.bp).length := by
    have := o.index_lt
    omega
  simp only [previous, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem sourcePred_zero (o : Occurrence D) (h : o.index = 0) :
    o.sourcePred = zm := by
  simp only [sourcePred, h, if_pos]

end Occurrence

namespace EvenOccurrence

variable {k : Fin 4}

end EvenOccurrence

end Tile.Construction.Orientation.SelectOccurrence



end

-- source: Tile.Construction.Seed.Seed
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Seed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] E N starInventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem decodeSeed_eq_raw (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (program scalePred decoder n y₀ mask words).decodeSeed
        Tile.Construction.Platform.Platform.tileIndex =
      (fullM runtimeLabel n y₀ mask words).raw := by
  exact Tile.Construction.Seed.MacroSeedValid.decodeSeed_eq_raw
      (platform := Tile.Construction.Platform.Platform.platform)
    (index := Tile.Construction.Platform.Platform.tileIndex) (ι := runtimeLabel) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) hlen (centre_stock mask) (productive_side_stock mask)
    scalePred decoder

end Tile.Construction.Seed.Seed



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

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph Tile.Construction.Orientation.SelectOccurrence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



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

theorem key_live (a : Params) : (key a).live = true := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  simp only [hk,DKey.live]

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG allShapesT inFace_some)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

/-- The receiving face of an entry carries a label. -/
theorem in_some (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) : (strTile p s b en en.ind).isSome = true := by
  have h := inFace_some ((allShapesT p b (written s b)).ent en hen).1
  simp only [strTile, relabel, h, Option.map_some, Option.isSome_some]

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute allShapesT inFace_some)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem recvR_of_inPort (r : Role) : recvR (inPort r) = .role r := by
  cases r with
  | tailRest i => rfl
  | tailFork => rfl
  | lower ph i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | west i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | middleFork => rfl
  | head i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega

theorem role_in (p : Parity) (k : Key) (r : Role) :
    roleTile p k r (inR r) = some (portSpell p k (inPort r)) := by
  have h := Tile.Construction.Passes.Out.BtermLiftJ.recv_face (inPort r)
  rw [recvR_of_inPort] at h
  simp only [roleTile, relabel, inR]
  change (sourceFaces r (inDir (inPort r))).map (portSpell p k) = _
  rw [show sourceFaces r (inDir (inPort r)) = some (inPort r) from h]
  rfl

theorem tail0_ym (p : Parity) (k : Key) :
    tail0Tile p k ym = some (Tile.Construction.Travel.TrvRoute.resetStart p k) := rfl

end Tile.Construction.Travel.TrvComponentOrient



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

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

/-- The new index decodes exactly the unchanged physical native manifest. -/
theorem simulator_seed_raw :
    (simulator code hcode hseed scalePred decoder).seed =
      let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
      (fullM Tile.Construction.Seed.Inventory.runtimeLabel code.tiles.length input.origin
        (input.mask hcode) (input.words hcode)).raw := by
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  change (Tile.Construction.Seed.Seed.program scalePred decoder code.tiles.length input.origin
      (input.mask hcode) (input.words hcode)).decodeSeed
          Tile.Construction.Platform.Platform.tileIndex = _
  exact Tile.Construction.Seed.Seed.decodeSeed_eq_raw scalePred decoder code.tiles.length
      input.origin
    (input.mask hcode) (input.words hcode) (input.words_length hcode)

end Tile.Construction.Platform.Construction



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

-- source: Tile.Construction.Orientation.Seed
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Seed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

theorem exposed_only_ports (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    Tile.Construction.Seed.Ports.ExposedOnlyPorts (Tile.Construction.Platform.Construction.simulator
        code hcode hseed 0 [])
      Tile.Construction.Seed.RootedNative.portP := by
  have hseedEq : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed =
      (Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed 0
          []).simulator.seed := by
    rw [Tile.Construction.Platform.Construction.simulator_seed_raw,
        Tile.Construction.Seed.RootedNative.native_seed_eq]
  intro q e tile hq ht label hface
  exact Tile.Construction.Seed.RootedNative.native_exposedOnlyPorts code hcode hseed 0 []
    q e tile (by rwa [← hseedEq]) (by rwa [← hseedEq]) label hface

/-- Contrapositive exposure, retaining the actual input label. -/
theorem occupied_of_input (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3)
    (tile : PhysicalTile 3 String) (input : Direction 3) (label : String)
    (hvalue : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
        position = some tile)
    (hface : tile input = some label)
    (hnotExposed : ¬ (input = zp ∧ Tile.Construction.Seed.RootedNative.portP label)) :
    ∃ neighbour, (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
      (nbr position input) = some neighbour := by
  cases hneighbour : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
      (nbr position input) with
  | some neighbour => exact ⟨neighbour,rfl⟩
  | none =>
    have hback : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
        (Position.translate input.opposite.step (nbr position input)) = some tile := by
      change (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
        (nbr (nbr position input) input.opposite) = some tile
      rw [nbr_nbr_opposite]
      exact hvalue
    have hface' : tile input.opposite.opposite = some label := by
      simpa only [Direction.opposite_opposite] using hface
    obtain ⟨hdown,hport⟩ := exposed_only_ports code hcode hseed
      (nbr position input) input.opposite tile hneighbour hback label hface'
    have hup : input = zp := by
      have h := congrArg Direction.opposite hdown
      have hvertical : Tile.Construction.Seed.Rooted.zDown.opposite = (zp : Direction 3) := rfl
      simpa only [Direction.opposite_opposite,hvertical] using h
    exact False.elim (hnotExposed ⟨hup,hport⟩)

end Tile.Construction.Orientation.Seed



end

-- source: Tile.Construction.Orientation.Outside
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Outside

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- A positive bond read from the other side. -/
theorem bond_symm (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

/-- A U* tile with a nonblank face is a certificate tile. -/
theorem mem_nonblank {u : PhysicalTile 3 String} (hu : u ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    {e : Direction 3} {l : String} (he : u e = some l) : u ∈ nonblankStock :=
  (Tile.Construction.Orientation.Projection.mem_nonblankStock_iff u).mpr
    ⟨hu, Tile.Construction.Orientation.Projection.nonblank_of_face u e l he⟩

theorem tile_stock (t : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile) :
    t.val ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  ((Tile.Construction.Orientation.Projection.mem_nonblankStock_iff t.val).mp t.property).1

section Cone

variable (X : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile → Prop)
  (input : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile → Direction 3)
  (Ex : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile → Direction 3 → Prop)

end Cone

end Tile.Construction.Orientation.Outside



end

-- source: Tile.Construction.Orientation.Cone
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Cone

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.Construction.Orientation.Outside (bond_symm mem_nonblank tile_stock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

section Cone

variable {Src : Type} (tile : Src → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (input : Src → Direction 3)

/-- **Contact for every role**, from the cone law and `ZmClosed`. -/
theorem contact (hlaw : ConeLaw tile input) (hzm : ZmClosed tile)
    (role : Role (certificate tile input)) (u : PhysicalTile 3 String) (e : Direction 3)
    (hstock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileOf role) u e) :
    (e = pred role ∧ Prev role u) ∨
      ∃ child : Role (certificate tile input), u = tileOf child ∧ e.opposite = pred child := by
  obtain ⟨label, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have hnb : u ∈ nonblankStock := mem_nonblank hstock hT
  have hprev : e = pred role → (e = pred role ∧ Prev role u) := by
    intro hd
    refine ⟨hd, hstock, label, ?_, ?_⟩
    · rw [← hd]; exact hX
    · rw [← hd]; exact hT
  have hchild : e.opposite ∈ (certificate tile input).predecessors ⟨u, hnb⟩ →
      ∃ child : Role (certificate tile input), u = tileOf child ∧ e.opposite = pred child :=
    fun h => ⟨⟨⟨u, hnb⟩, ⟨e.opposite, h⟩⟩, rfl, rfl⟩
  obtain ⟨t, d, hd⟩ := role
  change t.val e = some label at hX
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw t.val u e
      at hpos
  rcases (mem_predecessors tile input t d).mp hd with ⟨s, rfl, rfl⟩ | ⟨hXt, -, -⟩
  · rcases hlaw s u e hstock hpos with h | ⟨s', hu, hin⟩
    · exact Or.inl (hprev h)
    · subst hu
      exact Or.inr ⟨sourceRole tile input s', rfl, hin⟩
  · by_cases hdir : e = d
    · exact Or.inl (hprev hdir)
    · right
      apply hchild
      by_cases hXu : InCone tile ⟨u, hnb⟩
      · obtain ⟨s, hs⟩ := hXu
        have hsv : (tile s).val = u := congrArg Subtype.val hs
        have hpos' : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
            (tile s).val t.val
            e.opposite := by
          rw [hsv]; exact bond_symm _ _ _ hpos
        rcases hlaw s t.val e.opposite (tile_stock t) hpos' with h | ⟨s', ht, -⟩
        · exact (mem_predecessors tile input _ _).mpr (Or.inl ⟨s, hs, h.symm⟩)
        · exact absurd ⟨s', Subtype.ext ht⟩ hXt
      · refine (mem_predecessors tile input _ _).mpr (Or.inr ⟨hXu, ?_, ?_⟩)
        · change (u e.opposite).isSome = true
          rw [hT]; rfl
        · rintro ⟨⟨hz, l, hl, hp⟩, -⟩
          have he : e = zm := by
            rw [← Direction.opposite_opposite e, hz]; rfl
          have hl' : u zp = some label := by rw [← hz]; exact hT
          change u zp = some l at hl
          rw [hl'] at hl
          cases hl
          obtain ⟨s, hs⟩ := hzm t.val (tile_stock t) label (by rw [← he]; exact hX) hp
          exact hXt ⟨s, Subtype.ext hs⟩

/-- Every predecessor face is nonblank. -/
theorem nonblank_pred (hin : ∀ s, ((tile s).val (input s)).isSome = true)
    (role : Role (certificate tile input)) :
    ∃ label : String, tileOf role (pred role) = some label := by
  obtain ⟨t, d, hd⟩ := role
  change ∃ label : String, t.val d = some label
  rcases (mem_predecessors tile input t d).mp hd with ⟨s, rfl, rfl⟩ | ⟨-, hs, -⟩
  · exact Option.isSome_iff_exists.mp (hin s)
  · exact Option.isSome_iff_exists.mp hs

theorem exists_face (t : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile) :
    ∃ d, (t.val d).isSome = true := by
  have h := ((Tile.Construction.Orientation.Projection.mem_nonblankStock_iff t.val).mp t.property).2
  unfold nonblank at h
  obtain ⟨face, -, hf⟩ := List.any_eq_true.mp h
  exact ⟨_, hf⟩

/-- **Coverage**, unconditionally. -/
theorem coverage (t : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile) :
    ((certificate tile input).predecessors t).Nonempty := by
  by_cases hXt : InCone tile t
  · obtain ⟨s, hs⟩ := hXt
    exact ⟨input s, (mem_predecessors tile input t _).mpr (Or.inl ⟨s, hs, rfl⟩)⟩
  · obtain ⟨d, hdn⟩ := exists_face t
    by_cases hEx : Ex t d
    · obtain ⟨d', hd', hs'⟩ := hEx.2
      refine ⟨d', (mem_predecessors tile input t _).mpr (Or.inr ⟨hXt, hs', ?_⟩)⟩
      rintro ⟨⟨h, -⟩, -⟩
      exact hd' h
    · exact ⟨d, (mem_predecessors tile input t _).mpr (Or.inr ⟨hXt, hdn, hEx⟩)⟩

/-- The HEAD clause. -/
theorem head (hhead : ∀ (parity : Bool) (turn : Fin 4), ∃ s,
      (tile s).val = ordinaryHead parity turn ∧ input s = zm)
    (parity : Bool) (turn : Fin 4) :
    ∃ role : Role (certificate tile input), tileOf role = ordinaryHead parity turn ∧
      pred role = zm := by
  obtain ⟨s, ht, hi⟩ := hhead parity turn
  exact ⟨sourceRole tile input s, ht, hi⟩

/-- **The seed base, at every seed position** (root and other). -/
theorem base (hin : ∀ s, ((tile s).val (input s)).isSome = true)
    (hinOK : ∀ s, ¬ PortFace (tile s).val (input s)) (hgate : GateFaces)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (position : Position 3) (role : Role (certificate tile input))
    (hvalue : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
        position =
      some (tileOf role)) :
    InitiallyOccupied (certificate tile input) code hcode hseed position role := by
  obtain ⟨label, hl⟩ := nonblank_pred tile input hin role
  unfold InitiallyOccupied
  by_cases hport : pred role = zp ∧ Tile.Construction.Seed.RootedNative.portP label
  · obtain ⟨t, d, hd⟩ := role
    change d = zp ∧ _ at hport
    change t.val d = some label at hl
    obtain ⟨hz, hp⟩ := hport
    subst hz
    rcases (mem_predecessors tile input t zp).mp hd with ⟨s, rfl, hs⟩ | ⟨-, -, hEx⟩
    · exact absurd ⟨hs, label, hl, hp⟩ (hinOK s)
    · cases hn : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
          (nbr position zp) with
      | some n => exact ⟨n, hn⟩
      | none =>
        obtain ⟨d', hd', hs'⟩ := hgate code hcode hseed position t.val hvalue hn
        exact absurd ⟨⟨rfl, label, hl, hp⟩, d', hd', hs'⟩ hEx
  · exact Tile.Construction.Orientation.Seed.occupied_of_input code hcode hseed position
      (tileOf role)
      (pred role) label hvalue hl hport

/-- **All six clauses of `PaperStatic.Valid`** for the cone certificate. -/
theorem valid (hlaw : ConeLaw tile input) (hzm : ZmClosed tile)
    (hin : ∀ s, ((tile s).val (input s)).isSome = true)
    (hinOK : ∀ s, ¬ PortFace (tile s).val (input s))
    (hhead : ∀ (parity : Bool) (turn : Fin 4), ∃ s,
      (tile s).val = ordinaryHead parity turn ∧ input s = zm)
    (hgate : GateFaces) :
    Valid (certificate tile input) where
  coverage := coverage tile input
  nonblank_pred := nonblank_pred tile input hin
  contact := contact tile input hlaw hzm
  head := head tile input hhead
  root_base := fun code hcode _ hseed position role _ hvalue =>
    base tile input hin hinOK hgate code hcode hseed position role hvalue
  other_base := fun code hcode _ hseed position role _ hvalue =>
    base tile input hin hinOK hgate code hcode hseed position role hvalue

end Cone

end Tile.Construction.Orientation.Cone



end

-- source: Tile.Construction.Orientation.GateFaces
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.GateFaces

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock Tile.Checker.FiniteSeed

open Tile.Construction.Seed.MacroSeedValid (fullM centreM trunkT mem_fullM_centre)

open Tile.Construction.Seed.MacroSeedGlue (moveCell move move_injective raw_ne_none_of_mem)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- The emitted seed lists two distinct occupied cells. -/
theorem two_cells (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    ∃ p₁ p₂ : Position 3, p₁ ≠ p₂ ∧
      (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed p₁ ≠ none ∧
      (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed p₂ ≠ none := by
  rw [Tile.Construction.Platform.Construction.simulator_seed_raw]
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  let mask := input.mask hcode
  let c : ℕ → SeedCell 3 ℕ := fun j =>
    ⟨Tile.Construction.Seed.MacroSeedCensus.pos 0 0 (-15 - (j : ℤ)), (trunkT mask j).tile⟩
  have hc : ∀ j, j < 18 → c j ∈ centreM mask := fun j hj =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hm := fun j (hj : j < 18) => raw_ne_none_of_mem
    (mem_fullM_centre (ι := Tile.Construction.Seed.Inventory.runtimeLabel) (n := code.tiles.length)
      (y₀ := input.origin) (words := input.words hcode) (hc j hj))
  refine ⟨_, _, ?_, hm 0 (by norm_num), hm 1 (by norm_num)⟩
  intro h
  have h' := move_injective _ _ h
  have h2 := congrFun h' 2
  simp [c, Tile.Construction.Seed.MacroSeedCensus.pos] at h2

/-- **`GateFaces`.** -/
theorem gateFaces : Tile.Construction.Orientation.Cone.GateFaces := by
  intro code hcode hseed position t hpos hvac
  obtain ⟨q, hq, hqne⟩ : ∃ q, (Tile.Construction.Platform.Construction.simulator code hcode hseed 0
      []).seed q ≠ none ∧
      q ≠ position := by
    obtain ⟨p₁, p₂, hne, h₁, h₂⟩ := two_cells code hcode hseed
    by_cases h : p₁ = position
    · exact ⟨p₂, h₂, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨p₁, h₁, h⟩
  let side : Window 3 := fun p => decide (p ≠ position)
  have hcut : NontrivialCut (Tile.Construction.Platform.Construction.simulator code hcode hseed 0
      []).seed side := by
    refine ⟨⟨position, ?_, ?_⟩, ⟨q, hq, ?_⟩⟩
    · change _ ≠ none
      rw [hpos]; exact Option.some_ne_none _
    · simp [side]
    · simp [side, hqne]
  obtain ⟨edges, hedges, hweight⟩ :=
    (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed_stable side hcut
  rw [Tile.Construction.Platform.Construction.simulator_temperature] at hweight
  obtain ⟨f, hf⟩ : edges.Nonempty := by
    rcases Finset.eq_empty_or_nonempty edges with h | h
    · rw [h, Finset.sum_empty] at hweight; omega
    · exact h
  obtain ⟨hfc, hfn, hpb⟩ := hedges f hf
  have hcell : f.cell = position := by simpa [side] using hfc
  obtain ⟨u, hu⟩ := exists_neighbor_tile_of_positiveBond hpb
  unfold PositiveBond faceStrength at hpb
  rw [hcell, hpos, hu, Tile.Construction.Platform.Construction.simulator_glue] at hpb
  obtain ⟨l, hl, -⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpb
  refine ⟨f.direction, ?_, by rw [hl]; rfl⟩
  intro hz
  have hn : f.neighbor = nbr position zp := by
    change Position.translate f.direction.step f.cell = _
    rw [hcell, hz]; rfl
  rw [hn, hvac] at hu
  cases hu

end Tile.Construction.Orientation.GateFaces



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem dir_cases (q : Direction 3) :
    q = xm ∨ q = xp ∨ q = ym ∨ q = yp ∨ q = zm ∨ q = zp := by
  revert q; decide

theorem face_xp (κ : Kind) : κ.face xp = κ.fxp := rfl

theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := rfl

theorem saKind_face (κ : Kind) (q : Direction 3) (h1 : q ≠ xm) (h2 : q ≠ zp) :
    (Tile.Construction.Passes.Cbp.Elbow.saKind κ).face q = κ.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

theorem sbKind_face (κ2 κb : Kind) (q : Direction 3) (h1 : q ≠ zm) (h2 : q ≠ xp) :
    (Tile.Construction.Passes.Cbp.Elbow.sbKind κ2 κb).face q = κb.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd rfl h2
  · rfl
  · rfl
  · exact absurd rfl h1
  · rfl

theorem nbr_xm (p : Position 3) : nbr p xm = p + pos (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zp (p : Position 3) : nbr p zp = p + pos 0 0 1 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zm (p : Position 3) : nbr p zm = p + pos 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem pos_add (a b c d e g : ℤ) : pos a b c + pos d e g = pos (a + d) (b + e) (c + g) := by
  funext i; fin_cases i <;> rfl

theorem kchain_get : ∀ (l : List Slot), KChain l →
    ∀ (i : Nat) (h : i + 1 < l.length), KLink (l[i]'(by omega)) (l[i + 1]'h)
  | [], _, _, h => absurd h (by simp)
  | [_], _, _, h => absurd h (by simp)
  | x :: y :: rest, hc, i, h => by
    have hc' : KLink x y ∧ KChain (y :: rest) := hc
    cases i with
    | zero => exact hc'.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact kchain_get (y :: rest) hc'.2 i (by simp only [List.length_cons] at h ⊢; omega)

theorem uniqueB_face (D : Data) {o : Direction 3} {κ κ' : Kind} (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem uniqueRowB_face (D : Data) {b bp : Bool} {o : Direction 3} {κ κ' : Kind}
    (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem choiceB_face (D : Data) {b : Bool} {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a symbolic chain.** -/
theorem routeB_chain (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → KChain l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, occ, hch, h => by
    simp only [Data.routeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    refine ⟨⟨routeDirection x.1 y.1, hpos, ?_⟩,
      routeB_chain D b bp final (y :: rest) (x.1 :: occ)
        (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · exact uniqueB_face D hrecv
      · exact uniqueRowB_face D hrecv
    | choice =>
      rw [hm] at hrecv
      rw [hch y (by simp) hm]
      exact choiceB_face D hrecv bp

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem exitLUB_faces (D : Data) {κ : Kind} (h : D.exitLUB κ = true) :
    κ.face zp = some (D.launchClass, [Sel.t]) ∧ D.luKind.face zm =
        some (D.launchClass, [Sel.s]) := by
  unfold Data.exitLUB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.2⟩

theorem exitHeadB_faces (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    κ.face yp = some (D.resetClass, [Sel.key]) ∧
      ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k]) := by
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1, fun k hk => ?_⟩
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem wf_choice {D : Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem good_of_wf {D : Data} (hW : D.WF) : Good D where
  chain b bp := routeB_chain D b bp false _ _ (wf_choice hW b bp) (hW.routes b bp false)
  last b bp := by
    obtain ⟨x, hx, h1, hlu, hhd⟩ := wf_exits hW b bp
    exact ⟨x, hx, h1, (exitLUB_faces D hlu).1, (exitHeadB_faces D hhd).1⟩
  head b bp := by
    obtain ⟨x, -, -, hlu, -⟩ := wf_exits hW b bp
    exact ⟨_, hW.head b bp, rfl, (exitLUB_faces D hlu).2⟩
  headKey k hk := by
    obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
    exact (exitHeadB_faces D hhd).2 k hk

theorem storeMatch_spec {a b c : Slot} (h : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c =
    true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 ∧ a.2.1.fxm.isSome = true ∧
      b.2.1.fzp.isSome = true ∧ a.2.1.fzp = none ∧ c.2.1.fxp = none := by
  simp only [Tile.Construction.Passes.Cbp.Elbow.storeMatch, Bool.and_eq_true, decide_eq_true_eq]
      at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h4, h6, Option.isNone_iff_eq_none.mp h7, Option.isNone_iff_eq_none.mp h8⟩

/-- **The elbow keeps the chain**, and a link into the first slot from a foreign cell. -/
theorem elbow_chain : ∀ xs : List Slot, (xs.map Prod.fst).Nodup → KChain xs →
    KChain (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs) ∧
      ∀ p : Slot, p.1 ∉ xs.map Prod.fst → (∀ a ∈ xs.head?, KLink p a) →
        ∀ a ∈ (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head?, KLink p a
  | [], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a, b], _, hc => ⟨hc, fun _ _ h => h⟩
  | a :: b :: c :: rest, hnd, hc => by
    have hc' : KLink a b ∧ KLink b c ∧ KChain (c :: rest) := ⟨hc.1, hc.2.1, hc.2.2⟩
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · obtain ⟨hb1, hc1, ha, hb, haz, hcx⟩ := storeMatch_spec hit
      obtain ⟨Fa, hFa⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨Fb, hFb⟩ := Option.isSome_iff_exists.mp hb
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit]
      refine ⟨⟨⟨zp, nbr_zp a.1, Fa, hFa, hFa⟩, ⟨xm, ?_, Fb, hFb, hFb⟩, ?_⟩, ?_⟩
      · show nbr (a.1 + pos 0 0 1) xm = c.1
        rw [nbr_xm, hc1, add_assoc, pos_add]
        norm_num
      · -- the link out of `SB` keeps its face
        cases rest with
        | nil => trivial
        | cons d rest' =>
          have hcd : KLink c d ∧ KChain (d :: rest') := hc'.2.2
          refine ⟨?_, hcd.2⟩
          obtain ⟨o, hpos, F, hcF, hdF⟩ := hcd.1
          refine ⟨o, hpos, F, ?_, hdF⟩
          have hxp : o ≠ xp := by
            rintro rfl
            rw [face_xp, hcx] at hcF; exact absurd hcF (by simp)
          have hzm : o ≠ zm := by
            rintro rfl
            apply hnd.2.1.2
            refine List.mem_map.mpr ⟨d, by simp, ?_⟩
            rw [← hpos, nbr_zm, hc1, hb1, add_assoc, pos_add]
            norm_num
          show (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1).face o = some F
          rw [sbKind_face _ _ o hzm hxp]; exact hcF
      · intro p hp hpa a' ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        obtain ⟨o, hpos, F, hpF, haF⟩ := hpa a rfl
        refine ⟨o, hpos, F, hpF, ?_⟩
        have hzp : o.opposite ≠ zp := by
          intro h; rw [h, face_zp, haz] at haF; exact absurd haF (by simp)
        have hxm : o.opposite ≠ xm := by
          intro h
          apply hp
          simp only [List.map_cons, List.mem_cons]
          refine Or.inr (Or.inl ?_)
          rw [hb1, ← nbr_xm, ← h, ← hpos, nbr_nbr_opposite]
        show (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1).face o.opposite = some F
        rw [saKind_face _ _ hxm hzp]; exact haF
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := elbow_chain (b :: c :: rest) (by simpa using hnd.2) hc.2
      refine ⟨?_, fun p _ hpa a' ha' => ?_⟩
      · rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) with _ | ⟨e, E⟩
        · trivial
        · rw [hE] at ih
          refine ⟨ih.2 a (by simpa using hnd.1) (fun a'' h'' => ?_) e rfl, ih.1⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h''
          subst h''; exact hc'.1
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        exact hpa a rfl

/-- The elbow keeps the cell and the `+z`, `+y` faces of the last slot. -/
theorem elbow_last : ∀ (xs : List Slot) (y : Slot),
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast? = some y →
    ∃ x, xs.getLast? = some x ∧ y.1 = x.1 ∧ y.2.1.face zp = x.2.1.face zp ∧
      y.2.1.face yp = x.2.1.face yp
  | [], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a, b], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, y, h => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at h
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h ⊢
        subst h
        exact ⟨c, rfl, rfl, sbKind_face _ _ zp (by decide) (by decide),
          sbKind_face _ _ yp (by decide) (by decide)⟩
      | cons d rest' =>
        rw [List.getLast?_cons_cons] at h ⊢
        exact ⟨y, h, rfl, rfl, rfl⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        Tile.Construction.Tower.PredCell.getLast?_cons_ne a
            (Tile.Construction.Tower.PredCell.elbow_ne_nil b (c :: rest))] at h
      rw [List.getLast?_cons_cons]
      exact elbow_last (b :: c :: rest) y h

/-- The elbow keeps the cell and the `-z` face of the first slot. -/
theorem elbow_head (xs : List Slot) (y : Slot) (h :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head? = some y) :
    ∃ x, xs.head? = some x ∧ y.1 = x.1 ∧ y.2.1.face zm = x.2.1.face zm := by
  match xs, h with
  | [], h => exact ⟨y, h, rfl, rfl⟩
  | [a], h => exact ⟨y, h, rfl, rfl⟩
  | [a, b], h => exact ⟨y, h, rfl, rfl⟩
  | a :: b :: c :: rest, h =>
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨a, rfl, rfl, saKind_face _ _ (by decide) (by decide)⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl⟩

theorem good_elbow {D : Data} (hW : D.WF) : Good D.elbow where
  chain b bp := by
    have hnd : ((D.slots b bp).map Prod.fst).Nodup :=
      (List.nodup_append.mp (hW.nodup b bp false)).1
    exact (elbow_chain _ hnd ((good_of_wf hW).chain b bp)).1
  last b bp := by
    have hl : ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast?).map
        Prod.fst = some (pos 31 1 0) := by
      rw [Tile.Construction.Tower.PredCell.elbow_last_cell]; exact hW.last b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast? with
    | none => rw [hy] at hl; exact absurd hl (by simp)
    | some y =>
      rw [hy] at hl
      obtain ⟨x, hx, -, hzp, hyp⟩ := elbow_last _ y hy
      obtain ⟨x', hx', -, hzp', hyp'⟩ := (good_of_wf hW).last b bp
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, Option.some.inj hl, hzp.trans hzp', hyp.trans hyp'⟩
  head b bp := by
    obtain ⟨x, hx, hx1, hxz⟩ := (good_of_wf hW).head b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).head? with
    | none =>
      exfalso
      rcases hs : D.slots b bp with _ | ⟨s, l⟩
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hy
        rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (s :: l) with _ | ⟨e, E⟩
        · exact Tile.Construction.Tower.PredCell.elbow_ne_nil s l hE
        · rw [hE] at hy; exact absurd hy (by simp)
    | some y =>
      obtain ⟨x', hx', hy1, hyz⟩ := elbow_head _ y hy
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, hy1.trans hx1, hyz.trans hxz⟩
  headKey := (good_of_wf hW).headKey

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Prefix.EvenRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

theorem cell_eq (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    cell s b k = (route s b)[k] := by
  unfold cell
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

theorem mem_family_iff (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ) (hj : j < (route s b).length),
      ((route s b)[j]).2 = x := by
  change x ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  constructor
  · rintro ⟨⟨⟨s, b⟩, j⟩, rfl⟩
    exact ⟨s, b, j.val, j.isLt, rfl⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨⟨⟨s, b⟩, ⟨j, hj⟩⟩, rfl⟩

theorem mem_family_iff_cell (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ), j < (route s b).length ∧
      (cell s b j).2 = x := by
  rw [mem_family_iff]
  constructor
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩

theorem cell_mem (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    (cell s b k).2 ∈ family.stock :=
  (mem_family_iff_cell _).mpr ⟨s, b, k, hk, rfl⟩

end Tile.Construction.Prefix.EvenRoute



end

-- source: Tile.Construction.Family.OwnedBaseRecv
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseRecv

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned (Sz)

open Tile.Construction.Family.OwnedFrameZero (oddHeads)

open Tile.Construction.Family.OwnedSource

open Tile.Construction.Family.OwnedBaseAtWalk

open Tile.Construction.Prefix.PrefixeTypedOff (Off)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

noncomputable section

section NoRes

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.Backwrite (backwritePiece backwriteTile)

end NoRes

theorem spell_portLabel : labelSpell (.north (.lo true .head 3)) =
    Tile.Construction.Labels.DRPString.portLabel := by
  decide +kernel

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end

end Tile.Construction.Family.OwnedBaseRecv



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

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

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

/-- The seed port label of side `k` is the framed odd Q6SER HEAD launch. -/
theorem port_eq (k : Fin 4) :
    Tile.Construction.Seed.Inventory.runtimeLabel (Tile.Construction.Seed.ColumnsTdn.portCode, k) =
      Tile.Construction.Frames.Frozen.label k Tile.Construction.Labels.DRPString.portLabel := by
  have hname : Tile.Construction.Seed.Inventory.labelName
      Tile.Construction.Seed.ColumnsTdn.portCode =
      "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by
    simp only [Tile.Construction.Seed.Inventory.labelName,
        Tile.Construction.Seed.ColumnsTdn.portCode_name, Option.getD_some]
  rw [Tile.Construction.Seed.Inventory.runtimeLabel, hname]
  exact Tile.Construction.Prefix.ReaderCensus.render_tgt k

/-- The seed port label is the rendered HEAD launch `loHead`. -/
theorem port_render (k : Fin 4) :
    Tile.Construction.Seed.Inventory.runtimeLabel (Tile.Construction.Seed.ColumnsTdn.portCode, k) =
      Tile.Construction.Family.F0TaggedCore.render (Tile.Construction.Prefix.NativeSpell.loHead,
          k) := by
  rw [Tile.Construction.Seed.Inventory.runtimeLabel]
  simp only [Tile.Construction.Seed.Inventory.labelName,
      Tile.Construction.Seed.ColumnsTdn.portCode_name, Option.getD_some]
  rfl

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

/-- The U5 reader carries the port label on `zm`. -/
theorem reader_zm (k : Fin 4) :
    Tile.Construction.Prefix.NativeSpell.readerTile k zm =
        some (Tile.Construction.Frames.Frozen.label k
      (Tile.Construction.Prefix.Spelling.labelSpell (.north (.lo true .head 3)))) := by
  rw [Tile.Construction.Family.OwnedBaseRecv.spell_portLabel, ← port_eq,
      Tile.Construction.Prefix.NativeSpell.readerTile_zm, port_render]

/-- **The port receivers.**  Every U* tile with the side-`k` port label on `zm` is the odd
ordinary HEAD of frame `k`. -/
theorem port_receiver (k : Fin 4) (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hl : u zm = some (Tile.Construction.Seed.Inventory.runtimeLabel
        (Tile.Construction.Seed.ColumnsTdn.portCode, k))) :
    u = ordinaryHead true k := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with ⟨h5, -⟩ | hN
  · rw [← readerTile_eq]
    apply Tile.Construction.Family.N1HeadFibre.head_installed_no_extra k u h5
    rw [hl, port_render]
  · exfalso
    refine Tile.Construction.Prefix.StationContact.N_no_label (.north (.lo true .head 3)) k
      (Tile.Construction.Prefix.NativeSpell.readerTile k)
          (Tile.Construction.Prefix.NativeSpell.readerTile_installed k) zm (reader_zm k)
      u hN zm ?_
    rw [hl, port_eq, Tile.Construction.Family.OwnedBaseRecv.spell_portLabel]

/-- **`ZmClosed` for every cone containing the odd ordinary HEADs.** -/
theorem zmClosed_of_head {Src : Type} (tile : Src →
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
    (hhead : ∀ turn : Fin 4, ∃ s, (tile s).val = ordinaryHead true turn) : ZmClosed tile := by
  intro u hu l hl hp
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨s, hs⟩ := hhead k
  exact ⟨s, hs.trans (port_receiver k u hu hl).symm⟩

end Tile.Construction.Orientation.ResidueGate



end

-- source: Tile.Construction.Orientation.SelectOddExtras
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOddExtras

open Tile.ATAM Tile.Geometry

open Tile.Checker.CBPDescriptor (Template)

open Tile.Construction.Select.StoreSpelling (NoB NoByte)

open Tile.Construction.Select.Select (PTile Label xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index spell stem keyName)

open Tile.Construction.Orientation.SelectExtras (keyCode)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

attribute [local irreducible] Tile.Construction.Select.Select.Data.stock
    Tile.Construction.Select.Select.Data.rows

theorem source_input (key : Key) :
    sourceHead key ym = some (42, [keyCode key]) := rfl

end Tile.Construction.Orientation.SelectOddExtras



end

-- source: Tile.Construction.Orientation.Head
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Head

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

/-- **`ZmClosed`** for any cone containing the odd HEADs. -/
theorem zmClosed {S : Type}
    (tile' : S → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
    (hS : ∀ turn : Fin 4, ∃ s, (tile' s).val = ordinaryHead true turn) :
    Tile.Construction.Orientation.Cone.ZmClosed tile' :=
  Tile.Construction.Orientation.ResidueGate.zmClosed_of_head tile' hS

end Tile.Construction.Orientation.Head



end

-- source: Tile.Construction.Orientation.OriginGate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OriginGate

open Tile.ATAM Tile.Geometry Tile.Checker Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Row Slot Label PTile Data Mode Kind evalSel)

open Tile.Construction.Family.SelectKeyedRoute (xm xp ym yp zm zp)

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem input_face (j : Fin 4) : tile j (input j)=some
    (Tile.Construction.Family.OriginE.frameLabel j (Tile.Construction.Family.OriginE.tag
        "c43-r1-RET:ret[D,gate]")) := by
  fin_cases j <;> rfl

theorem hin (j : Fin 4) : (tile j (input j)).isSome=true := by rw [input_face];rfl

theorem hinOK (j : Fin 4) : ¬Tile.Construction.Orientation.Cone.PortFace (tile j) (input j) := by
  rintro ⟨h,-⟩
  fin_cases j <;> cases h

end Tile.Construction.Orientation.OriginGate



end

-- source: Tile.Construction.Orientation.Oddsel
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Oddsel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Select.Select.Data (occList)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk)

open Tile.Construction.Orientation.SelectOccurrence (Occurrence)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

noncomputable section

namespace Transport

open Tile.Construction.Odd.CbpRegistration.Elbow

open Tile.Construction.Passes.Cbp.StationLinks

theorem chain_pair (l : List Slot) (hc : KChain l)
    (j : Nat) (x y : Slot) (hx : l[j]? = some x) (hy : l[j + 1]? = some y) :
    KLink x y := by
  obtain ⟨hxlt, hxeq⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hylt, hyeq⟩ := List.getElem?_eq_some_iff.mp hy
  have hh := kchain_get l hc j hylt
  simpa only [hxeq, hyeq] using hh

theorem preceding_link {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index ≠ 0) : KLink o.previous o.slot := by
  have hnext : (D.slots o.row.b o.row.bp)[o.index - 1 + 1]? = some o.slot := by
    have heq : o.index - 1 + 1 = o.index := by omega
    simpa only [heq] using o.slot_at
  exact chain_pair _ (G.chain o.row.b o.row.bp)
    (o.index - 1) o.previous o.slot (o.previous_at hi) hnext

theorem input_zero {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index = 0) :
    o.sourceTile o.sourcePred = some (D.launchClass, [o.row.s]) := by
  obtain ⟨x, hx, _, hf⟩ := G.head o.row.b o.row.bp
  have ho : (D.slots o.row.b o.row.bp).head? = some o.slot := by
    rw [List.head?_eq_getElem?]
    simpa only [hi] using o.slot_at
  have hxs : x = o.slot := Option.some.inj (hx.symm.trans ho)
  subst x
  rw [o.sourcePred_zero hi]
  change (o.slot.2.1.face zm).map
    (fun f => (f.1, f.2.map (evalSel D.keyOf o.row))) = _
  rw [hf]
  rfl

theorem input_exists {D : Data} (G : Good D) (o : Occurrence D) :
    ∃ l : Label, o.sourceTile o.sourcePred = some l := by
  by_cases hi : o.index = 0
  · exact ⟨_, input_zero G o hi⟩
  · obtain ⟨e, he, F, _, hf⟩ := preceding_link G o hi
    have hd := Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr
      o.previous.1 o.slot.1 e he
    have hp : o.sourcePred = e.opposite := by
      simp only [Occurrence.sourcePred, if_neg hi, hd]
    refine ⟨(F.1, F.2.map (evalSel D.keyOf o.row)), ?_⟩
    rw [hp]
    change (o.slot.2.1.face e.opposite).map _ = _
    rw [hf]
    rfl

theorem new_good (k : Fin 4) : Good (Tile.Construction.Family.Select.oddData k).elbow :=
  good_elbow (odd_wf k)

end Transport

namespace OddOccurrence

variable {k : Fin 4}

theorem input_face (o : OddOccurrence k) :
    o.tile o.pred = (o.sourceTile o.sourcePred).map
      (fun l =>
          Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  unfold tile pred renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Labels.SelExhaustion.σk_symm]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def]

theorem input_of_source (o : OddOccurrence k) (l : Label)
    (hl : o.sourceTile o.sourcePred = some l) :
    o.tile o.pred = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  rw [o.input_face, hl]
  rfl

theorem source_input_exists (o : OddOccurrence k) :
    ∃ l : Label, o.sourceTile o.sourcePred = some l :=
  Transport.input_exists (Transport.new_good k) o

theorem input_exists (o : OddOccurrence k) :
    ∃ l : String, o.tile o.pred = some l := by
  obtain ⟨l, hl⟩ := o.source_input_exists
  exact ⟨_, o.input_of_source l hl⟩

end OddOccurrence

namespace OddSupport

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

end OddSupport

namespace OldReceiver

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OddHead

open Tile.Construction.Orientation.SelectOddExtras (sourceHead sourceBlank source_input)

open Tile.Construction.Family.SelectKeyedRoute (Key)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

theorem rendered_face (k : Fin 4) (v : Tile.Construction.Select.Select.PTile)
    (d : Direction 3) :
    renderSelect k true v (σk k d) =
      (v d).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def]

theorem input_face (k : Fin 4) (key : Key) :
    tile k key (pred k) = some (inputLabel k key) := by
  rw [tile, pred, rendered_face, source_input] <;> rfl

end OddHead

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station _ o => Option.isSome_iff_exists.mpr o.input_exists
  | .head k key => by
      change (OddHead.tile k key (OddHead.pred k)).isSome = true
      rw [OddHead.input_face]
      rfl

end

end Tile.Construction.Orientation.Oddsel



end

-- source: Tile.Construction.Orientation.DepositBlock
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.DepositBlock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock starInventory E N
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Platform.Construction.simulator

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true := by
  intro s
  exact congrArg Option.isSome
    (Tile.Construction.Orientation.Deposit.input_face s.a s.turn s.i)

/-- The designated input is not a seed-port face. -/
theorem hinOK : ∀ s : Src,
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) := by
  intro s hportFace
  obtain ⟨_, l, hl, hport⟩ := hportFace
  obtain ⟨k, rfl⟩ := hport
  have hN : tileRaw s ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff _).mpr ⟨s.a, s.turn, s.i, rfl⟩
  refine Tile.Construction.Prefix.StationContact.N_no_label (.north (.lo true .head 3)) k
    (Tile.Construction.Prefix.NativeSpell.readerTile k)
        (Tile.Construction.Prefix.NativeSpell.readerTile_installed k) zm
    (Tile.Construction.Orientation.ResidueGate.reader_zm k) (tileRaw s) hN zp ?_
  rw [hl, Tile.Construction.Orientation.ResidueGate.port_eq,
      Tile.Construction.Family.OwnedBaseRecv.spell_portLabel]

end Tile.Construction.Orientation.DepositBlock



end

-- source: Tile.Construction.Orientation.Prefixe
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Prefixe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.stationPiece
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.seg
      Tile.Construction.Prefix.EvenRoute.segStart

/-- Every in-range occurrence belongs to one of the nine original segments.
This is an arithmetic partition of concatenated list lengths. -/
theorem segment_of_index (s : State) (b : Bool) (k : Nat)
    (hk : k < (route s b).length) :
    ∃ X : Seg, ∃ i : Nat, i < (seg s b X).length ∧ k = segStart s b X + i := by
  have hlen := congrArg List.length (route_eq s b)
  simp only [List.length_append] at hlen
  by_cases h0 : k < segStart s b .reader + (seg s b .reader).length
  · refine ⟨.reader, k - segStart s b .reader, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h1 : k < segStart s b .store + (seg s b .store).length
  · refine ⟨.store, k - segStart s b .store, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h2 : k < segStart s b .double + (seg s b .double).length
  · refine ⟨.double, k - segStart s b .double, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h3 : k < segStart s b .ret + (seg s b .ret).length
  · refine ⟨.ret, k - segStart s b .ret, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h4 : k < segStart s b .lo + (seg s b .lo).length
  · refine ⟨.lo, k - segStart s b .lo, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h5 : k < segStart s b .marker + (seg s b .marker).length
  · refine ⟨.marker, k - segStart s b .marker, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h6 : k < segStart s b .detour + (seg s b .detour).length
  · refine ⟨.detour, k - segStart s b .detour, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h7 : k < segStart s b .guide + (seg s b .guide).length
  · refine ⟨.guide, k - segStart s b .guide, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  refine ⟨.fork, k - segStart s b .fork, ?_, ?_⟩ <;>
    simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega

section Reader

open Tile.Construction.Prefix.ReaderSchedule (Edge ordinal out targetRole)

open Tile.Construction.Prefix.EvenReaderGeometry Tile.Construction.Prefix.EvenReaderRoute

end Reader

section Return

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (returnFirst)

end Return

/-- Every source has its authentic, nonblank designated input. -/
theorem hin (s : Src) : (tileRaw s (input s)).isSome = true := by
  obtain ⟨X, i, hi, hk⟩ := segment_of_index s.state s.bit s.index.val s.index.isLt
  have hn : (cell s.state s.bit s.index.val).2
      (inDir s.state s.bit s.index.val) ≠ none := by
    rw [hk]
    exact segment_input_nonblank s.state s.bit X i hi
  rw [tileRaw, input, tile_face]
  cases hv : (cell s.state s.bit s.index.val).2 (inDir s.state s.bit s.index.val) with
  | none => exact (hn hv).elim
  | some l => rfl

/-- The seed port is an odd HEAD LO3 label. Compare literal characters only. -/
theorem seed_port_chars : Tile.Construction.Labels.DRPString.portLabel.toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
        '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6', 'S',
        'E', 'R', '.', 'H', 'E', 'A', 'D', ',', '3', ']', ']', ']'] := by
  rfl

theorem seed_port_closed : Tile.Construction.Prefix.EvenSourceLabels.Closed
    Tile.Construction.Labels.DRPString.portLabel := by
  unfold Tile.Construction.Prefix.EvenSourceLabels.Closed
  rw [seed_port_chars]
  decide

/-- None of the finitely many grammar stems starts the odd seed port.
The decision is over fixed character lists, never over tiles or a stock. -/
theorem seed_port_not_stemmed : ¬ Tile.Construction.Prefix.EvenSourceLabels.Stemmed
    Tile.Construction.Labels.DRPString.portLabel := by
  unfold Tile.Construction.Prefix.EvenSourceLabels.Stemmed
  rw [seed_port_chars]
  decide

/-- A closed even-source label remains separate from every framed seed port. -/
theorem shaped_not_port (turn : Fin 4) (l : String)
    (h : Tile.Construction.Prefix.EvenSourceLabels.Shaped l) :
    ¬ Tile.Construction.Seed.RootedNative.portP (Tile.Construction.Frames.Frozen.label turn l) := by
  rintro ⟨k, hk⟩
  rw [Tile.Construction.Orientation.ResidueGate.port_eq] at hk
  have he := (Tile.Construction.Family.ProbeTailOwnStrings.label_eq_of_closed h.2 seed_port_closed
      hk).2
  exact seed_port_not_stemmed (he ▸ h.1)

/-- Every actual even-station face label is separate from the seed port. -/
theorem station_face_not_port (turn : Fin 4) (s : State) (b : Bool)
    (k : Nat) (hk : k < (route s b).length) (d : Direction 3) (l : String)
    (hf : Tile.Construction.Frames.Frozen.tile turn (cell s b k).2 (turnJ turn d) = some l) :
    ¬ Tile.Construction.Seed.RootedNative.portP l := by
  rw [tile_face] at hf
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hf
  exact shaped_not_port turn g
    (Tile.Construction.Prefix.EvenSourceLabels.station_shaped _ (cell_mem s b k hk) d g hg)

theorem hinOK (s : Src) : ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [← hz] at hl
  exact station_face_not_port s.turn s.state s.bit s.index.val s.index.isLt
    (inDir s.state s.bit s.index.val) l hl hport

end Tile.Construction.Orientation.Prefixe



end

-- source: Tile.Construction.Orientation.Trv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedVariables false

namespace Tile.Construction.Orientation.Trv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port Role)

open Tile.Construction.Passes.Lift.Lift1J (Ent)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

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

theorem tileRaw_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    tileRaw (.station f p s b en hen hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvStationOrient.strTile p s
          b en) := rfl

theorem tileRaw_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    tileRaw (.role f p k r hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.roleTile p
          k r) := rfl

theorem tileRaw_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    tileRaw (.tail f p k hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.tail0Tile
          p k) := rfl

theorem input_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    input (.station f p s b en hen hmem) = Tile.Construction.Travel.TrvStationOrient.rot f en.ind :=
        rfl

theorem input_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    input (.role f p k r hmem) = Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Travel.TrvComponentOrient.inR r) :=
  rfl

theorem input_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    input (.tail f p k hmem) = Tile.Construction.Travel.TrvStationOrient.rot f ym := rfl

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

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f p s b en hen _ => by
      rw [tileRaw_station, input_station, frozen_isSome]
      exact Tile.Construction.Travel.TrvStationOrient.in_some p s b en hen.out
  | .role f p k r _ => by
      rw [tileRaw_role, input_role, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.role_in p k r]
      rfl
  | .tail f p k _ => by
      rw [tileRaw_tail, input_tail, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.tail0_ym]
      rfl

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing)

open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell)

open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free)

end Tile.Construction.Orientation.Trv



end

-- source: Tile.Construction.Orientation.Closure
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Closure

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

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .base s => Tile.Construction.Orientation.OrientationCertificate.hin s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.hin s
  | .trv s => Tile.Construction.Orientation.Trv.hin s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.hin s
  | .originGate j => Tile.Construction.Orientation.OriginGate.hin j
  | .q6e s => Tile.Construction.Orientation.Prefixe.hin s

theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s)
  | .base s => Tile.Construction.Orientation.OrientationCertificate.hinOK s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.hinOK s
  | .trv s => Tile.Construction.Orientation.Trv.hinOK s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.hinOK s
  | .originGate j => Tile.Construction.Orientation.OriginGate.hinOK j
  | .q6e s => Tile.Construction.Orientation.Prefixe.hinOK s

theorem tile_val (s : Src) : (tile s).val = tileRaw s := by rw [tile]

theorem hhead (parity : Bool) (turn : Fin 4) :
    ∃ s : Src, (tile s).val = ordinaryHead parity turn ∧ input s = zm :=
  ⟨.base (.head (parity, turn)), rfl, rfl⟩

theorem zmClosed : Tile.Construction.Orientation.Cone.ZmClosed tile :=
  Tile.Construction.Orientation.Head.zmClosed tile (fun turn => ⟨.base (.head (true, turn)), rfl⟩)

theorem coneLaw_of_sumCase (hlaw : ∀ s : Src, SumCase s) :
    Tile.Construction.Orientation.Cone.ConeLaw tile input := by
  intro s u e hu hpos
  rw [tile_val] at hpos
  rcases hlaw s u e hu hpos with h | ⟨s', h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨s', by rw [tile_val]; exact h1, h2⟩

theorem existsCertificate_of_sumCase_proof (hlaw : ∀ s : Src, SumCase s) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ExistsCertificate :=
  ⟨Tile.Construction.Orientation.Cone.certificate tile input,
    Tile.Construction.Orientation.Cone.valid tile input (coneLaw_of_sumCase hlaw) zmClosed
      (fun s => hin s) (fun s => hinOK s) hhead Tile.Construction.Orientation.GateFaces.gateFaces⟩

end Tile.Construction.Orientation.Closure



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Closure in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ (hlaw : ∀ s : Src, SumCase s),
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ExistsCertificate :=
  @Tile.Construction.Orientation.Closure.existsCertificate_of_sumCase_proof
end
