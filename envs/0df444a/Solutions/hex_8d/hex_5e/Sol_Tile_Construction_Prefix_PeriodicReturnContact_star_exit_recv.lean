-- Prove2me | solution 1 for Tile.Construction.Prefix.PeriodicReturnContact.star_exit_recv
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T20:16:04.449204+00:00
-- url     : https://prove2.me/submissions/2852bc80-0d40-4d4b-913f-340cabe237b7

import Definitions.hex_9a.hex_8b.Def_Tile_Construction_Prefix_PeriodicReturnContact
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Theorems.hex_e4.hex_45.Thm_Tile_Construction_Family_FChain_f_installed_free
import Theorems.hex_5f.hex_91.Thm_Tile_Construction_Family_ProbeTailChainPrivateClass_foreign_installed_free
import Init.Core
import Init.Data.Option.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean.Elab.Tactic.Omega
import Mathlib.Data.String.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Tactic.SplitIfs
import Std.Data.String.ToNat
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
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Computability.Primrec.List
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Finset.Empty
import Lean
import Lean.Elab.Tactic
import Mathlib.Data.List.Infix
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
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
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

end Tile.Construction.Labels.SourceLabelGrammar



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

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

-- source: Tile.Construction.Family.LabelOwnershipCore
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry

namespace Family

/-- A label rejected by a family's grammar on the queried face has empty fibre.
Stock membership supplies a generator witness to which the contract applies. -/
theorem fibre_eq_empty_of_faceLabelsIn
    {Label : Type} [DecidableEq Label]
    {F : Family Label} {P : Direction 3 → Label → Prop}
    (hF : F.FaceLabelsIn P) (e : Direction 3) (l : Label)
    (hl : ¬ P e l) :
    F.fibre e (some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  apply hl
  apply hF i e l
  rw [hi]
  exact he

end Family

end Tile.Construction.Family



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

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_stock_image {j : Fin 4} {F : Tile.Construction.Family.Family String}
    {s : PhysicalTile 3 String} (hs : s ∈ F.stock) :
    tile j s ∈ (family j F).stock := by
  rw [stock_family]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Prefix.Return
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Return

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ recipe.stock ↔ ∃ r : Role, faces r = t := recipe.mem_stock_iff

end Tile.Construction.Prefix.Return



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Odd.StationQueryHeads
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

theorem QueryHead.text_eq_qprefix (q : QueryHead) :
    q.text = "c43-r1-Q" ++ q.qtail := by
  cases q <;> rfl

theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

theorem framed_prefix_ne (a b x y : String) (j k : Fin 4) (n : Nat)
    (ha : n < a.toList.length) (hb : n < b.toList.length)
    (hne : a.toList[n]? ≠ b.toList[n]?) :
    Tile.Construction.Frames.Frozen.label j (a ++ x) ≠
        Tile.Construction.Frames.Frozen.label k (b ++ y) := by
  intro h
  have he := congrArg (fun s : String => s.toList[n]?) h
  change ((a ++ x) ++ Tile.Construction.Frames.Frozen.suffix j).toList[n]? =
    ((b ++ y) ++ Tile.Construction.Frames.Frozen.suffix k).toList[n]? at he
  rw [String.append_assoc, String.append_assoc,
    prefix_char _ _ _ ha, prefix_char _ _ _ hb] at he
  exact hne he

theorem spellingHeadSepCheck_true (h : SpellingHead) (q : QueryHead) :
    spellingHeadSepCheck h q = true := by
  cases h <;> cases q <;> decide

theorem spellingHead_separates (h : SpellingHead) (q : QueryHead) :
    h.cut q < h.text.toList.length ∧
      h.cut q < q.text.toList.length ∧
      h.text.toList[h.cut q]? ≠ q.text.toList[h.cut q]? :=
  of_decide_eq_true (spellingHeadSepCheck_true h q)

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Return.PeriodicReturnSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

/-- Decimal spellings retain the unbounded natural index. -/
theorem lab_injective (phase : String) : Function.Injective (lab phase) := by
  intro m n h
  apply Nat.repr_injective
  apply (String.append_right_inj _).mp
  exact (String.append_left_inj "]").mp h

/-- Fixed-prefix extraction does not reduce the unknown decimal suffix. -/
theorem prefixed_mark (head tail : String) (h : 29 < head.toList.length) :
    (head ++ tail).toList[29]? = head.toList[29]? := by
  rw [String.toList_append]
  exact List.getElem?_append_left h

/-- A fixed character separates every constructor, including the two seams. -/
theorem spell_mark (p : Port) : (spell p).toList[29]? = some (mark p) := by
  cases p with
  | entrance n =>
      have hs : spell (.entrance n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefixed_mark _ _ (by decide)
  | middle n =>
      have hs : spell (.middle n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefixed_mark _ _ (by decide)
  | terminal n =>
      have hs : spell (.terminal n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefixed_mark _ _ (by decide)
  | forkIn => rfl
  | continuePort => rfl
  | stopPort => rfl
  | fromHead => rfl
  | toQ0 => rfl

/-- Exact production spelling, not an assumed injective abstract encoder. -/
theorem spell_injective : Function.Injective spell := by
  intro p q h
  have hm : mark p = mark q := by
    apply Option.some.inj
    rw [← spell_mark, ← spell_mark, h]
  cases p <;> cases q <;> simp only [mark] at hm
  all_goals first
    | exact absurd hm (by decide)
    | rfl
    | exact congrArg Port.entrance (lab_injective "entrance" h)
    | exact congrArg Port.middle (lab_injective "middle" h)
    | exact congrArg Port.terminal (lab_injective "terminal" h)

/-- Equality of an actual String face reflects the semantic source port. -/
theorem faces_eq_some_iff (r : Role) (e : Direction 3) (p : Port) :
    faces r e = some (spell p) ↔ typedFaces r e = some p := by
  unfold faces facesWith
  cases h : typedFaces r e with
  | none => simp
  | some q => simp only [Option.map_some, Option.some.injEq]
              exact ⟨fun h => spell_injective h, fun h => congrArg spell h⟩

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Probe.NorthBase
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

/-- Both frames append only after the arbitrary source/query suffixes. -/
theorem framed_prefix_ne (a b x y : String) (j k : Fin 4) (n : Nat)
    (ha : n < a.toList.length) (hb : n < b.toList.length)
    (hne : a.toList[n]? ≠ b.toList[n]?) :
    Tile.Construction.Frames.Frozen.label j (a ++ x) ≠
        Tile.Construction.Frames.Frozen.label k (b ++ y) := by
  intro h
  have he := congrArg (fun s : String => s.toList[n]?) h
  change ((a ++ x) ++ Tile.Construction.Frames.Frozen.suffix j).toList[n]? =
    ((b ++ y) ++ Tile.Construction.Frames.Frozen.suffix k).toList[n]? at he
  rw [String.append_assoc, String.append_assoc,
    prefix_char _ _ _ ha, prefix_char _ _ _ hb] at he
  exact hne he

theorem spellingHead_separates (h : SpellingHead) :
    7 < h.text.toList.length ∧
      7 < ("c43-r1-Q" : String).toList.length ∧
      h.text.toList[7]? ≠ ("c43-r1-Q" : String).toList[7]? := by
  cases h <;> decide

/-- Factor the shared northBase literal once, before any semantic case split. -/
theorem northBase_prefix (raw : String) :
    ∃ rest : String, northBase raw = "c43-r1-n" ++ rest := by
  refine ⟨"orth[north17[base," ++ raw ++ "]]", ?_⟩
  change "c43-r1-north[north17[base," ++ raw ++ "]]" = _
  rw [show ("c43-r1-north[north17[base," : String) =
    "c43-r1-n" ++ "orth[north17[base," from rfl]
  simp only [String.append_assoc]

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Race.Race55PrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

theorem framed_prefix_ne (a b x y : String) (j k : Fin 4) (n : Nat)
    (ha : n < a.toList.length) (hb : n < b.toList.length)
    (hne : a.toList[n]? ≠ b.toList[n]?) :
    Tile.Construction.Frames.Frozen.label j (a ++ x) ≠
        Tile.Construction.Frames.Frozen.label k (b ++ y) := by
  intro h
  have he := congrArg (fun s : String => s.toList[n]?) h
  change ((a ++ x) ++ Tile.Construction.Frames.Frozen.suffix j).toList[n]? =
    ((b ++ y) ++ Tile.Construction.Frames.Frozen.suffix k).toList[n]? at he
  rw [String.append_assoc, String.append_assoc,
    prefix_char _ _ _ ha, prefix_char _ _ _ hb] at he
  exact hne he

theorem rlab_append_ne_q (family : String) (args : List String)
    (extra : String) (j k : Fin 4) (tail : String)
    (hlen : 7 < ("c43-r1-" ++ family ++ "[").toList.length)
    (hchar : ("c43-r1-" ++ family ++ "[").toList[7]? ≠
      ("c43-r1-Q" : String).toList[7]?) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Labels.SourceSpell.rlab family
        args ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  simpa only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc] using
    (framed_prefix_ne ("c43-r1-" ++ family ++ "[") "c43-r1-Q"
      (String.intercalate "," args ++ "]" ++ extra) tail j k 7
      hlen (by decide) hchar)

/-- Every constructor uses one of g/r/n/e/R/w at character 7. The entire
constructor argument list and every appended suffix remain unconstrained. -/
theorem baseSpell_append_ne_q (b : Race55Source.BaseLabel) (extra : String)
    (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (Race55Source.baseSpell b ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  cases b <;> simp only [Race55Source.baseSpell, Tile.Construction.Labels.SourceSpell.chain]
  all_goals apply rlab_append_ne_q <;> decide

/-- Side and outer-frame tags cannot change the separating source character.
The source side, source frame, and query frame are independent. -/
theorem framed_spell_ne_q (g : Race55Source.Label) (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (Race55Source.spell g) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  exact baseSpell_append_ne_q g.2 ("#side" ++ toString g.1.val) j k tail

end Tile.Construction.Race.Race55PrivateExclusion



end

-- source: Tile.Construction.Return.PeriodicReturnEndpoints
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

/-- The final direct-return port has no forward receiver inside this family;
the actual CHAIN successor is the separately classified odd seal cap. -/
theorem toQ0_forward_absent (r : Role) : typedFaces r xp ≠ some .toQ0 := by
  intro h
  cases r with
  | entrance j =>
      simp only [typedFaces, entranceTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | fork => simpa [typedFaces, forkTile, xm, xp, ym, yp, zm, zp] using h
  | middle j =>
      simp only [typedFaces, middleTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      simp only [typedFaces, terminalTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.PeriodicReturnSupport
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

theorem tile2_twoSupported (a b : Direction 3) (ga gb : Port) :
    TwoSupported (tile2 a ga b gb) := by
  refine ⟨a, b, ?_⟩
  intro e ha hb
  simp only [tile2, if_neg ha, if_neg hb]

/-- Symbolic source-role cases, with no enumeration of the finite phase index. -/
theorem serial_twoSupported (r : Role) (hr : r ≠ .fork) : TwoSupported (typedFaces r) := by
  cases r with
  | entrance i =>
      simp only [typedFaces, entranceTile]
      split_ifs <;> exact tile2_twoSupported _ _ _ _
  | fork => exact (hr rfl).elim
  | middle i =>
      simp only [typedFaces, middleTile]
      split_ifs <;> exact tile2_twoSupported _ _ _ _
  | terminal i =>
      simp only [typedFaces, terminalTile]
      split_ifs <;> exact tile2_twoSupported _ _ _ _

theorem twoSupported_map {A B : Type} (t : PhysicalTile 3 A)
    (f : A → B) (σ : Direction 3 ≃ Direction 3) (ht : TwoSupported t) :
    TwoSupported (fun e => (t (σ e)).map f) := by
  obtain ⟨a, b, h⟩ := ht
  refine ⟨σ.symm a, σ.symm b, ?_⟩
  intro e ha hb
  have ha' : σ e ≠ a := by
    intro he
    apply ha
    simpa only [Equiv.symm_apply_apply] using congrArg σ.symm he
  have hb' : σ e ≠ b := by
    intro he
    apply hb
    simpa only [Equiv.symm_apply_apply] using congrArg σ.symm he
  change (t (σ e)).map f = none
  rw [h _ ha' hb']
  rfl

theorem odd_serial_twoSupported (r : Role) (hr : r ≠ .fork) :
    TwoSupported (faces r) :=
  twoSupported_map _ spell (Equiv.refl _) (serial_twoSupported r hr)

theorem odd_fork_zm : faces .fork zm = some (spell .forkIn) := rfl

theorem twoSupported_ne_three {Label : Type} (t u : PhysicalTile 3 Label)
    (ht : TwoSupported t) (x y z : Direction 3)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : u x ≠ none) (hy : u y ≠ none) (hz : u z ≠ none) : t ≠ u := by
  intro heq
  subst u
  obtain ⟨a, b, h⟩ := ht
  have hmem : ∀ e, t e ≠ none → e = a ∨ e = b := by
    intro e he
    by_cases ha : e = a
    · exact Or.inl ha
    · right
      by_contra hb
      exact he (h e ha hb)
  rcases hmem x hx with hxa | hxb <;>
    rcases hmem y hy with hya | hyb <;>
    rcases hmem z hz with hza | hzb <;> simp_all

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Probe.NorthTransitionGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem north_store_prefix (tr : Transition) (edge : StoreEdge) :
    ∃ rest : String, northPortSpell (.store tr edge) = "c43-r1-n" ++ rest := by
  cases edge with
  | saSa2 => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sa-sa2" ++ "]")
  | saSb => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sa-sb" ++ "]")
  | sbSc => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sb-sc" ++ "]")

theorem north_northPath_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.northPath tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("np[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_evenJog_prefix (tr : Transition) (edge : Fin 2) :
    ∃ rest : String, northPortSpell (.evenJog tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("even-jog[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")

theorem north_evenDrop_prefix (tr : Transition) (edge : Fin 2) :
    ∃ rest : String, northPortSpell (.evenDrop tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("even-drop[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")

theorem north_oddRepair_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.oddRepair tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("odd-repair[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_returnPath_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.returnPath tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("return[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_bridge_prefix (tr : Transition) (number : Fin 2) (outgoing : Bool) :
    ∃ rest : String, northPortSpell (.bridge tr number outgoing) = "c43-r1-n" ++ rest := by
  refine ⟨"orth[north17[bridge," ++ transitionSpell tr ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]", ?_⟩
  change "c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]" = _
  rw [show ("c43-r1-north[north17[bridge," : String) =
    "c43-r1-n" ++ "orth[north17[bridge," from rfl]
  simp only [String.append_assoc]

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Probe.NorthInputGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem north_lo_prefix (p : Parity) (s : State) (n : Nat) :
    ∃ rest : String, northPortSpell (.lo p s n) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]")

theorem north_ln_prefix (p : Parity) (s : State) (n : Fin 2) :
    ∃ rest : String, northPortSpell (.ln p s n) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("ln[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n.val ++ "]")

theorem north_bi_prefix (p : Parity) (s : State) :
    ∃ rest : String, northPortSpell (.bi p s) = "c43-r1-n" ++ rest := by
  exact northBase_prefix ("bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")

theorem north_cp_prefix (p : Parity) (s : State) :
    ∃ rest : String, northPortSpell (.cp p s) = "c43-r1-n" ++ rest := by
  exact northBase_prefix ("cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")

theorem north_branch_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.branch p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("branch[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_q_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.q p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("q[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_d_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.d p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("d[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_sa_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.sa p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Probe.PrivateGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem northPortSpell_prefix (p : NorthPort) :
    ∃ rest : String, northPortSpell p = "c43-r1-n" ++ rest := by
  cases p with
  | lo p s n => exact north_lo_prefix p s n
  | ln p s n => exact north_ln_prefix p s n
  | bi p s => exact north_bi_prefix p s
  | cp p s => exact north_cp_prefix p s
  | branch p s b => exact north_branch_prefix p s b
  | q p s b => exact north_q_prefix p s b
  | d p s b => exact north_d_prefix p s b
  | sa p s b => exact north_sa_prefix p s b
  | store tr edge => exact north_store_prefix tr edge
  | northPath tr edge => exact north_northPath_prefix tr edge
  | evenJog tr edge => exact north_evenJog_prefix tr edge
  | evenDrop tr edge => exact north_evenDrop_prefix tr edge
  | oddRepair tr edge => exact north_oddRepair_prefix tr edge
  | returnPath tr edge => exact north_returnPath_prefix tr edge
  | bridge tr number outgoing => exact north_bridge_prefix tr number outgoing

/-- The three actual GuidePort constructors split into guide and edge heads. -/
theorem guidePortSpell_prefix (p : Parity) (s : State) (g : GuidePort) :
    ∃ (h : SpellingHead) (rest : String), guidePortSpell p s g = h.text ++ rest := by
  cases g with
  | entrance =>
    refine ⟨.guide, "uide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]", ?_⟩
    change "c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]" = _
    rw [show ("c43-r1-guide-in[" : String) = "c43-r1-g" ++ "uide-in[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | edge i =>
    refine ⟨.edge,
      "dge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
        toString i.val ++ "]", ?_⟩
    change "c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ toString i.val ++ "]" = _
    rw [show ("c43-r1-edge[guide," : String) = "c43-r1-e" ++ "dge[guide," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | fork =>
    refine ⟨.guide, "uide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]", ?_⟩
    change "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]" = _
    rw [show ("c43-r1-guide-fork[" : String) = "c43-r1-g" ++ "uide-fork[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]

/-- The complete actual PROBE Label serializer has only north, guide, and
resetStart constructors. Semantic states and all indices remain arbitrary. -/
theorem labelSpell_prefix (g : Label) :
    ∃ (h : SpellingHead) (rest : String), labelSpell g = h.text ++ rest := by
  cases g with
  | north p =>
    obtain ⟨rest, he⟩ := northPortSpell_prefix p
    exact ⟨.north, rest, he⟩
  | guide p s port => exact guidePortSpell_prefix p s port
  | resetStart p key =>
    refine ⟨.reset, "eset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]", ?_⟩
    change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" = _
    rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]

/-- An arbitrary extra source suffix includes, in particular, the actual
side-zero repair suffix. Source and query frames are independent. -/
theorem labelSpell_append_ne_q (g : Label) (extra : String)
    (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (labelSpell g ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  obtain ⟨h, rest, he⟩ := labelSpell_prefix g
  obtain ⟨hlen, qlen, hne⟩ := spellingHead_separates h
  rw [he, String.append_assoc]
  exact framed_prefix_ne h.text "c43-r1-Q" (rest ++ extra) tail j k 7
    hlen qlen hne

theorem labelSpell_ne_q (g : Label) (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (labelSpell g) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  simpa only [String.append_empty] using
    labelSpell_append_ne_q g "" j k tail

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Return.PeriodicReturnFibres
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

theorem toQ0_forward_stock_empty :
    recipe.stock.filter (fun t => t xp = some (spell .toQ0)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
  obtain ⟨r, rfl⟩ := (mem_stock_iff t).mp ht
  exact toQ0_forward_absent r ((faces_eq_some_iff r xp .toQ0).mp he)

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Probe.RepairGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp)

open Tile.Construction.Prefix.ProbeReader

/-- Side-zero repair can only append to an existing label. This contract
does not require any correctness assumption about the terminalFork detector. -/
theorem sideZeroFork_faces (t : PhysicalTile 3 String)
    (ht : ∀ (d : Direction 3) (s : String), t d = some s →
      ∃ (g : Label) (extra : String), labelSpell g ++ extra = s)
    (d : Direction 3) (s : String) (h : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d =
        some s) :
    ∃ (g : Label) (extra : String), labelSpell g ++ extra = s := by
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at h
  split_ifs at h
  · obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, extra, hg⟩ := ht yp s0 hs0
    refine ⟨g, extra ++ "#side0", ?_⟩
    rw [← String.append_assoc, hg]
    exact he
  · exact ht d s h

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Return.PeriodicReturnEvenExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.Return

theorem prefix_char (head tail : String) (i : Nat) (h : i < head.toList.length) :
    (head ++ tail).toList[i]? = head.toList[i]? := by
  rw [String.toList_append]
  exact List.getElem?_append_left h

/-- Direct adapter to the production family-fibre API. -/
theorem family_fibre_eq (e : Direction 3) (p : Port) :
    family.fibre e (some (spell p)) =
      recipe.stock.filter (fun t => t e = some (spell p)) := by
  simp only [family, Tile.Construction.Family.Family.fibre, Recipe.family_stock]

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.PeriodicReturnFramedExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.Return

open Tile.Construction.Labels.SourceLabelGrammar

/-- Closed is proved from the final literal; no restriction on the decimal index. -/
theorem lab_closed (phase : String) (n : Nat) : Closed (lab phase n) :=
  lastChar_append ("c43-r1-Q6SER-periodic-return[" ++ phase ++ "," ++ toString n)
    (b := "]") (by decide)

theorem spell_closed (p : Port) : Closed (spell p) := by
  cases p with
  | entrance n => exact lab_closed _ _
  | middle n => exact lab_closed _ _
  | terminal n => exact lab_closed _ _
  | forkIn => rfl
  | continuePort => rfl
  | stopPort => rfl
  | fromHead => rfl
  | toQ0 => rfl

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Probe.PrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeFamily

/-- Every nonblank face is an actual ProbeReader labelSpell. The witness is
extracted from the production physicalSpell map, without opening any role census. -/
theorem source_faces : stringFamily.FaceLabelsIn
    (fun _ s => ∃ g : Label, labelSpell g = s) := by
  intro i d s h
  change (stationFamily.gen i d).map labelSpell = some s at h
  obtain ⟨g, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, he⟩

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Odd.StationGuideGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- The three actual GuidePort constructors split into guide and edge heads. -/
theorem guidePortSpell_prefix (p : Parity) (s : State) (g : GuidePort) :
    ∃ (h : SpellingHead) (rest : String), guidePortSpell p s g = h.text ++ rest := by
  cases g with
  | entrance =>
    refine ⟨.guide, "uide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]", ?_⟩
    change "c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]" = _
    rw [show ("c43-r1-guide-in[" : String) = "c43-r1-g" ++ "uide-in[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | edge i =>
    refine ⟨.edge,
      "dge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
        toString i.val ++ "]", ?_⟩
    change "c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ toString i.val ++ "]" = _
    rw [show ("c43-r1-edge[guide," : String) = "c43-r1-e" ++ "dge[guide," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | fork =>
    refine ⟨.guide, "uide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]", ?_⟩
    change "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]" = _
    rw [show ("c43-r1-guide-fork[" : String) = "c43-r1-g" ++ "uide-fork[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Odd.StationNorthBase
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- Factor the shared northBase literal once, before any semantic case split. -/
theorem northBase_prefix (raw : String) :
    ∃ rest : String, northBase raw = "c43-r1-n" ++ rest := by
  refine ⟨"orth[north17[base," ++ raw ++ "]]", ?_⟩
  change "c43-r1-north[north17[base," ++ raw ++ "]]" = _
  rw [show ("c43-r1-north[north17[base," : String) =
    "c43-r1-n" ++ "orth[north17[base," from rfl]
  simp only [String.append_assoc]

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Prefix.WorkingReset
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.WorkingReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

open Tile.Construction.Prefix.Stitch (ResetPhase points producer finalDirection)

/-- Source-local fibre characterization keeps the geometric reset witness
rather than a generated stock row. Full-stock exclusion remains separate. -/
theorem mem_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ r : ResetRole, faces r = t ∧ t d = some l := by
  rw [Tile.Construction.Family.Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨r,hr⟩,he⟩ => ⟨r,hr,he⟩, fun ⟨r,hr,he⟩ => ⟨⟨r,hr⟩,he⟩⟩

end Tile.Construction.Prefix.WorkingReset



end

-- source: Tile.Construction.Odd.StationNorthTransitionGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem north_store_prefix (tr : Transition) (edge : StoreEdge) :
    ∃ rest : String, northPortSpell (.store tr edge) = "c43-r1-n" ++ rest := by
  cases edge with
  | saSa2 => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sa-sa2" ++ "]")
  | saSb => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sa-sb" ++ "]")
  | sbSc => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sb-sc" ++ "]")

theorem north_northPath_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.northPath tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("np[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_evenJog_prefix (tr : Transition) (edge : Fin 2) :
    ∃ rest : String, northPortSpell (.evenJog tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("even-jog[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")

theorem north_evenDrop_prefix (tr : Transition) (edge : Fin 2) :
    ∃ rest : String, northPortSpell (.evenDrop tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("even-drop[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")

theorem north_oddRepair_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.oddRepair tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("odd-repair[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_returnPath_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.returnPath tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("return[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_bridge_prefix (tr : Transition) (number : Fin 2) (outgoing : Bool) :
    ∃ rest : String, northPortSpell (.bridge tr number outgoing) = "c43-r1-n" ++ rest := by
  refine ⟨"orth[north17[bridge," ++ transitionSpell tr ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]", ?_⟩
  change "c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]" = _
  rw [show ("c43-r1-north[north17[bridge," : String) =
    "c43-r1-n" ++ "orth[north17[bridge," from rfl]
  simp only [String.append_assoc]

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Odd.StationNorthInputGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem north_lo_prefix (p : Parity) (s : State) (n : Nat) :
    ∃ rest : String, northPortSpell (.lo p s n) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]")

theorem north_ln_prefix (p : Parity) (s : State) (n : Fin 2) :
    ∃ rest : String, northPortSpell (.ln p s n) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("ln[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n.val ++ "]")

theorem north_bi_prefix (p : Parity) (s : State) :
    ∃ rest : String, northPortSpell (.bi p s) = "c43-r1-n" ++ rest := by
  exact northBase_prefix ("bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")

theorem north_cp_prefix (p : Parity) (s : State) :
    ∃ rest : String, northPortSpell (.cp p s) = "c43-r1-n" ++ rest := by
  exact northBase_prefix ("cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")

theorem north_branch_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.branch p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("branch[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_q_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.q p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("q[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_d_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.d p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("d[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_sa_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.sa p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Odd.StationNorthGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem northPortSpell_prefix (p : NorthPort) :
    ∃ rest : String, northPortSpell p = "c43-r1-n" ++ rest := by
  cases p with
  | lo p s n => exact north_lo_prefix p s n
  | ln p s n => exact north_ln_prefix p s n
  | bi p s => exact north_bi_prefix p s
  | cp p s => exact north_cp_prefix p s
  | branch p s b => exact north_branch_prefix p s b
  | q p s b => exact north_q_prefix p s b
  | d p s b => exact north_d_prefix p s b
  | sa p s b => exact north_sa_prefix p s b
  | store tr edge => exact north_store_prefix tr edge
  | northPath tr edge => exact north_northPath_prefix tr edge
  | evenJog tr edge => exact north_evenJog_prefix tr edge
  | evenDrop tr edge => exact north_evenDrop_prefix tr edge
  | oddRepair tr edge => exact north_oddRepair_prefix tr edge
  | returnPath tr edge => exact north_returnPath_prefix tr edge
  | bridge tr number outgoing => exact north_bridge_prefix tr number outgoing

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Odd.StationLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- Constructor-derived grammar of the actual recursive Label serializer.
The downDown case keeps its arbitrary nested label without inspecting it. -/
theorem labelSpell_prefix (g : Label) :
    ∃ (h : SpellingHead) (rest : String), labelSpell g = h.text ++ rest := by
  cases g with
  | north p =>
    obtain ⟨rest, he⟩ := northPortSpell_prefix p
    exact ⟨.north, rest, he⟩
  | downDown g =>
    refine ⟨.down, "9-down[z9-down[" ++ labelSpell g ++ "]]", ?_⟩
    change "z9-down[z9-down[" ++ labelSpell g ++ "]]" = _
    rw [show ("z9-down[z9-down[" : String) = "z" ++ "9-down[z9-down[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | entryRoute => exact ⟨.ser, "entry-route]", rfl⟩
  | guide p s port => exact guidePortSpell_prefix p s port
  | resetStart p key =>
    refine ⟨.reset, "eset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]", ?_⟩
    change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" = _
    rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | doubleIn p s b =>
    refine ⟨.double, "in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "]", ?_⟩
    change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "]" = _
    rw [show ("c43-r1-Q6SER-double-in[" : String) =
      "c43-r1-Q6SER-double-" ++ "in[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | doubleOut p s b =>
    refine ⟨.double, "out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "]", ?_⟩
    change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "]" = _
    rw [show ("c43-r1-Q6SER-double-out[" : String) =
      "c43-r1-Q6SER-double-" ++ "out[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | doubleEdge p s b i =>
    refine ⟨.edge, "dge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "," ++ toString i.val ++ "]", ?_⟩
    change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" = _
    rw [show ("c43-r1-edge[Q6SER,double-store," : String) =
      "c43-r1-e" ++ "dge[Q6SER,double-store," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | markIn p s =>
    refine ⟨.seal, guidePortSpell p s .entrance ++ "]", ?_⟩
    change ("c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s .entrance) ++ "]" =
      "c43-r1-Q6SEAL-mark[" ++ (guidePortSpell p s .entrance ++ "]")
    exact String.append_assoc
  | markEdge p s i =>
    refine ⟨.edge, "dge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++
      "," ++ toString i ++ "]", ?_⟩
    change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++
      "," ++ toString i ++ "]" = _
    rw [show ("c43-r1-edge[Q6SEAL,mark," : String) =
      "c43-r1-e" ++ "dge[Q6SEAL,mark," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | backwriteIn => exact ⟨.ser, "backwrite,o,in]", rfl⟩
  | backwriteEdge i =>
    refine ⟨.edge, "dge[Q6SER,backwrite,o," ++ toString i.val ++ "]", ?_⟩
    change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" = _
    rw [show ("c43-r1-edge[Q6SER,backwrite,o," : String) =
      "c43-r1-e" ++ "dge[Q6SER,backwrite,o," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | backwriteResume => exact ⟨.ser, "backwrite,o,resume]", rfl⟩

/-- Every actual typed station label is separated from all four private query
heads. Source/query frames, source suffix, and query suffix are independent. -/
theorem labelSpell_append_ne_private (g : Label) (extra : String)
    (j k : Fin 4) (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (labelSpell g ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  obtain ⟨h, rest, he⟩ := labelSpell_prefix g
  obtain ⟨hlen, qlen, hne⟩ := spellingHead_separates h q
  rw [he, String.append_assoc]
  exact framed_prefix_ne h.text q.text (rest ++ extra) tail j k (h.cut q)
    hlen qlen hne

theorem labelSpell_ne_private (g : Label) (j k : Fin 4)
    (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (labelSpell g) ≠
        Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  simpa only [String.append_empty] using
    labelSpell_append_ne_private g "" j k q tail

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Head.EvenStationPrivateGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenStationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.EvenStation

open Tile.Construction.Odd.StationPrivateExclusion

theorem head_ne_private (h : SpellingHead) (extra : String)
    (j k : Fin 4) (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (h.text ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  obtain ⟨ha, hb, he⟩ := spellingHead_separates h q
  exact framed_prefix_ne _ _ _ _ j k _ ha hb he

/-- Even spelling changes only the two backwrite boundaries; both remain in
the real Q6SER bracket namespace, distinct from all four private CHAIN heads. -/
theorem evenSpell_ne_private (g : Label) (j k : Fin 4)
    (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (evenSpell g) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  cases g with
  | backwriteIn => exact head_ne_private .ser "backwrite,e,in]" j k q tail
  | backwriteResume => exact head_ne_private .ser "backwrite,e,resume]" j k q tail
  | _ => exact labelSpell_ne_private _ j k q tail

/-- Detour edge indices stay arbitrary; the actual prefix is enough. -/
theorem backwriteEdge_ne_private (i : Nat) (j k : Fin 4)
    (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (backwriteEdge i) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  have he : backwriteEdge i = SpellingHead.edge.text ++
      ("dge[Q6SER,backwrite,e," ++ toString i ++ "]") := by
    change "c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]" = _
    rw [show ("c43-r1-edge[Q6SER,backwrite,e," : String) =
      "c43-r1-e" ++ "dge[Q6SER,backwrite,e," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  rw [he]
  exact head_ne_private .edge _ j k q tail

/-- Exact actual detour constructor: arbitrary source index and all directions. -/
theorem detourTile_ne_private (i : Fin detour.length) (d : Direction 3)
    (j k : Fin 4) (q : QueryHead) (tail : String) :
    (detourTile i d).map (Tile.Construction.Frames.Frozen.label j) ≠
      some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail)) := by
  intro h
  unfold detourTile at h
  split_ifs at h
  all_goals first
    | exact head_ne_private .ser "backwrite,e,in]" j k q tail (Option.some.inj h)
    | exact head_ne_private .ser "backwrite,e,resume]" j k q tail (Option.some.inj h)
    | exact backwriteEdge_ne_private _ j k q tail (Option.some.inj h)
    | cases h

end Tile.Construction.Head.EvenStationPrivateExclusion



end

-- source: Tile.Construction.Odd.StationPrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.OddFamily

/-- Each nonblank face of the actual source family is a production labelSpell.
No station-role or generated-stock census is needed. -/
theorem source_faces : stringFamily.FaceLabelsIn
    (fun _ s => ∃ g : Label, labelSpell g = s) := by
  intro i d s h
  change (stationFamily.gen i d).map labelSpell = some s at h
  obtain ⟨g, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, he⟩

/-- The same extraction through the exact physical Tile.Construction.Frames.Frozen tile map. -/
theorem framed_faces (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j stringFamily).FaceLabelsIn
      (fun _ s => ∃ g : Label, Tile.Construction.Frames.Frozen.label j (labelSpell g) = s) := by
  intro i d s h
  change (stringFamily.gen i _).map (Tile.Construction.Frames.Frozen.label j) = some s at h
  obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, rfl⟩ := source_faces i _ s0 hs0
  exact ⟨g, he⟩

/-- Actual Z10B odd-station family exclusion at every independently framed
private CHAIN head, on every direction, and with any query suffix. -/
theorem oddStation_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    (Tile.Construction.Frames.Frozen.family j stringFamily).fibre d
      (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) = ∅ := by
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn (framed_faces j)
  rintro ⟨g, he⟩
  exact labelSpell_ne_private g j k q tail he

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Head.EvenStationPrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenStationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

theorem spellTile_ne_private (t : PhysicalTile 3
    Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (d : Direction 3) (j k : Fin 4) (q : QueryHead) (tail : String) :
    (spellTile t d).map (Tile.Construction.Frames.Frozen.label j) ≠
      some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail)) := by
  intro he
  change ((t d).map evenSpell).map (Tile.Construction.Frames.Frozen.label j) = _ at he
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact evenSpell_ne_private g j k q tail he

/-- Every actual occurrence lies in one of the two typed source blocks or in
the real direct-even detour. Its position and the state transition are free. -/
theorem stationPiece_ne_private (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (a : Position 3 × PhysicalTile 3 String) (ha : a ∈ stationPiece s b)
    (d : Direction 3) (j k : Fin 4) (q : QueryHead) (tail : String) :
    (a.2 d).map (Tile.Construction.Frames.Frozen.label j) ≠
      some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail)) := by
  simp only [stationPiece, List.mem_append] at ha
  rcases ha with (ha | ha) | ha
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact spellTile_ne_private x.2 d j k q tail
  · split_ifs at ha with htrigger
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact detourTile_ne_private i d j k q tail
    · cases ha
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact spellTile_ne_private x.2 d j k q tail

/-- Uses the actual physically deduplicated Recipe family, not a surrogate
union or an arbitrary list of label-safe tiles. -/
theorem evenStation_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    (Tile.Construction.Frames.Frozen.family j family).fibre d
      (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Frames.Frozen.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  change u ∈ recipe.family.stock at hu
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at hu
  obtain ⟨i, rfl⟩ := (Tile.Construction.Prefix.Index.Recipe.mem_stock_iff recipe).mp hu
  exact stationPiece_ne_private i.1.1 i.1.2 _
    (List.getElem_mem i.2.isLt) _ j k q tail he

end Tile.Construction.Head.EvenStationPrivateExclusion



end

-- source: Tile.Construction.Prefix.SealLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.SealLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- Exact physical stock image of the retained cap, west, head and fork roles. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  rfl

end Tile.Construction.Prefix.SealLN



end

-- source: Tile.Construction.Reset.SealDirectReturnSources
section

set_option autoImplicit false

namespace Tile.Construction.Reset.SealDirectReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.SealLN

open Tile.Checker.TreeStock (xp zp)

/-- The serial constructor cannot manufacture the replay-only direct port. -/
theorem serial_ne_directReturn (p : Phase) (i : Fin (points p).length)
    (d : Direction 3) : serialTile p i d ≠ some .directReturn := by
  intro h
  unfold serialTile at h
  split_ifs at h
  all_goals first
    | cases h
    | cases p <;> simp_all [firstPort, finalPort]

/-- Exact patched retained-cap source: unique role and unique physical face. -/
theorem typed_directReturn_source (r : Role) (d : Direction 3)
    (h : typedFaces r d = some .directReturn) :
    r = .cap capZero ∧ d = xp := by
  cases r with
  | cap i =>
      change capTile i d = _ at h
      unfold capTile at h
      by_cases hz : i.val = 0 ∧ d = zp
      · rw [if_pos hz] at h
        cases h
      · rw [if_neg hz] at h
        by_cases hx : i.val = 0 ∧ d = xp
        · have hi : i = capZero := Fin.ext hx.1
          exact ⟨congrArg Role.cap hi, hx.2⟩
        · rw [if_neg hx] at h
          exact False.elim (serial_ne_directReturn .cap (capIndex i) d h)
  | west i => exact False.elim (serial_ne_directReturn .west i d h)
  | head i => exact False.elim (serial_ne_directReturn .head i d h)
  | fork =>
      simp only [typedFaces, forkTile] at h
      split_ifs at h <;> cases h

theorem cap_zero_receives : typedFaces (.cap capZero) xp = some .directReturn := by
  simp only [typedFaces, capTile, capZero]
  decide

end Tile.Construction.Reset.SealDirectReturn



end

-- source: Tile.Construction.Probe.ResetPrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact constructor grammar for all reset ports, including the discarded bridge.
The installed retained family is handled below by its actual subtype generator. -/
theorem reset_spell_prefix (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    ∃ (h : SpellingHead) (rest : String),
      Tile.Construction.Prefix.ProbeResetLN.spell p = h.text ++ rest := by
  cases p with
  | edge p ph i =>
      refine ⟨.edge, "dge[" ++ Tile.Construction.Prefix.ProbeResetLN.phaseStem p ph ++ "," ++
        toString i ++ "]", ?_⟩
      change "c43-r1-edge[" ++ Tile.Construction.Prefix.ProbeResetLN.phaseStem p ph ++ "," ++
        toString i ++ "]" = _
      rw [show ("c43-r1-edge[" : String) = "c43-r1-e" ++ "dge[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | continueIn p =>
      refine ⟨.reset, "eset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",continue]", ?_⟩
      change "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",continue]" = _
      rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | terminalIn p =>
      refine ⟨.reset, "eset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",terminal]", ?_⟩
      change "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",terminal]" = _
      rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | tailFork p =>
      refine ⟨.reset, "eset-tail-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          "]", ?_⟩
      change "c43-r1-reset-tail-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          "]" = _
      rw [show ("c43-r1-reset-tail-fork[" : String) = "c43-r1-r" ++ "eset-tail-fork[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | lower p first =>
      refine ⟨.reset, "eset-lower[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        (if first then ",first]" else ",middle]"), ?_⟩
      change "c43-r1-reset-lower[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        (if first then ",first]" else ",middle]") = _
      rw [show ("c43-r1-reset-lower[" : String) = "c43-r1-r" ++ "eset-lower[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | westIn p =>
      refine ⟨.reset, "eset-west-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]",
          ?_⟩
      change "c43-r1-reset-west-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" =
          _
      rw [show ("c43-r1-reset-west-in[" : String) = "c43-r1-r" ++ "eset-west-in[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | arrive p =>
      refine ⟨.reset, "eset-arrive[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]",
          ?_⟩
      change "c43-r1-reset-arrive[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
      rw [show ("c43-r1-reset-arrive[" : String) = "c43-r1-r" ++ "eset-arrive[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | upper p =>
      refine ⟨.reset, "eset-upper[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]",
          ?_⟩
      change "c43-r1-reset-upper[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
      rw [show ("c43-r1-reset-upper[" : String) = "c43-r1-r" ++ "eset-upper[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | launch p => exact labelSpell_prefix (.north (.lo (!p) .head 3))
  | r2 => exact ⟨.reset, "2-port[]", rfl⟩

theorem reset_spell_ne_q (p : Tile.Construction.Prefix.ProbeResetLN.Port)
    (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Prefix.ProbeResetLN.spell p) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  obtain ⟨h, rest, he⟩ := reset_spell_prefix p
  obtain ⟨hlen, qlen, hne⟩ := spellingHead_separates h
  rw [he]
  exact framed_prefix_ne h.text "c43-r1-Q" rest tail j k 7 hlen qlen hne

/-- Actual keepReset subtype, not an assumed inventory membership predicate. -/
theorem reset_source_faces : Tile.Construction.FrameZero.Probe.resetFamily.FaceLabelsIn
    (fun _ s => ∃ p : Tile.Construction.Prefix.ProbeResetLN.Port,
      Tile.Construction.Prefix.ProbeResetLN.spell p = s) := by
  intro i d s h
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val d).map
    Tile.Construction.Prefix.ProbeResetLN.spell = some s at h
  obtain ⟨p, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, he⟩

theorem reset_framed_faces (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Probe.resetFamily).FaceLabelsIn
      (fun _ s => ∃ p : Tile.Construction.Prefix.ProbeResetLN.Port,
        Tile.Construction.Frames.Frozen.label j (Tile.Construction.Prefix.ProbeResetLN.spell p) =
            s) := by
  intro i d s h
  change (Tile.Construction.FrameZero.Probe.resetFamily.gen i _).map
      (Tile.Construction.Frames.Frozen.label j) = some s at h
  obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p, rfl⟩ := reset_source_faces i _ s0 hs0
  exact ⟨p, he⟩

theorem probeReset_fibre_empty (j k : Fin 4) (d : Direction 3) (tail : String) :
    (Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Probe.resetFamily).fibre d
      (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn (reset_framed_faces j)
  rintro ⟨p, he⟩
  exact reset_spell_ne_q p j k tail he

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Probe.StationPrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeReader

/-- Both branches of the actual repair preserve the appended-label grammar. -/
theorem repair_faces (t : PhysicalTile 3 String)
    (ht : ∀ (d : Direction 3) (s : String), t d = some s →
      ∃ (g : Label) (extra : String), labelSpell g ++ extra = s)
    (d : Direction 3) (s : String) (h : Tile.Construction.FrameZero.Probe.repair t d = some s) :
    ∃ (g : Label) (extra : String), labelSpell g ++ extra = s := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · exact sideZeroFork_faces t ht d s h
  · exact ht d s h

/-- The actual production stationFamily is the actual ProbeFamily map repair. -/
theorem station_source_faces : Tile.Construction.FrameZero.Probe.stationFamily.FaceLabelsIn
    (fun _ s => ∃ (g : Label) (extra : String), labelSpell g ++ extra = s) := by
  intro i d s h
  change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) d =
    some s at h
  refine repair_faces _ ?_ d s h
  intro d0 s0 hs0
  obtain ⟨g, he⟩ := source_faces i d0 s0 hs0
  exact ⟨g, "", by simpa only [String.append_empty] using he⟩

theorem station_framed_faces (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Probe.stationFamily).FaceLabelsIn
      (fun _ s => ∃ (g : Label) (extra : String),
        Tile.Construction.Frames.Frozen.label j (labelSpell g ++ extra) = s) := by
  intro i d s h
  change (Tile.Construction.FrameZero.Probe.stationFamily.gen i _).map
      (Tile.Construction.Frames.Frozen.label j) =
    some s at h
  obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, extra, rfl⟩ := station_source_faces i _ s0 hs0
  exact ⟨g, extra, he⟩

/-- No terminalFork classification, deleted-key census, or stock oracle is used. -/
theorem probeStation_fibre_empty (j k : Fin 4) (d : Direction 3) (tail : String) :
    (Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Probe.stationFamily).fibre
        d
      (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn (station_framed_faces j)
  rintro ⟨g, extra, he⟩
  exact labelSpell_append_ne_q g extra j k tail he

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts
section

set_option autoImplicit false

namespace Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) := by
  simp only [resetTile, incomingDir, if_pos rfl]

end Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts



end

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryCompat
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) :=
  Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts.resetTile_incoming p i

end Tile.Construction.Reset.WorkingResetGeometry



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

theorem family_stock : family.stock = oldFamily.stock ∪ privateFamily.stock :=
  Tile.Construction.Family.Family.stock_union _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.Probe.RepairKeySupport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RepairKeySupport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.Prefix.Return (zm)

open Tile.Construction.Return.PeriodicReturnFibres (TwoSupported)

/-- The inverse direction action fixes the downward face for every quarter turn. -/
theorem dirPerm_symm_zm (q : QuarterTurn) :
    (Tile.Construction.Family.FrameAction.dirPerm q).symm zm = zm := by
  cases q <;> rfl

/-- Exact production frame transport at the fixed downward face. -/
theorem frozen_zm (j : Fin 4) (t : PhysicalTile 3 String) :
    Tile.Construction.Frames.Frozen.tile j t zm = (t zm).map
        (Tile.Construction.Frames.Frozen.label j) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply, dirPerm_symm_zm]

/-- No label or support approximation is used in this rotated-face identity. -/
theorem oldFork_rot_apply (j : Fin 4) (p : Bool) (d : Direction 3) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j d) =
      (Tile.Construction.Prefix.InventoryRepair.sideZeroFork (sourceFork p) d).map
        (Tile.Construction.Frames.Frozen.label j) := by
  simp only [oldFork, Tile.Construction.Frames.Frozen.tile, Equiv.symm_apply_apply]

theorem oldFork_rot_xm (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.xm) =
      some (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Race.Race55Source.baseSpell
          (.guideFork p))) := by
  rw [oldFork_rot_apply]
  rfl

theorem oldFork_rot_yp (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.yp) =
      some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++ "#side0")) := by
  rw [oldFork_rot_apply]
  rfl

theorem oldFork_rot_zp (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.zp) =
      some (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Race.Race55Source.baseSpell
          (.launchNorth p))) := by
  rw [oldFork_rot_apply]
  rfl

/-- The old deletion key has no downward port in any actual physical frame. -/
theorem oldFork_zm (j : Fin 4) (p : Bool) : oldFork j p zm = none := by
  rw [oldFork, frozen_zm]
  rfl

/-- A two-supported physical tile cannot be an old deletion key, independently
of the source frame and the key frame. -/
theorem twoSupported_ne_oldFork (t : PhysicalTile 3 String) (ht : TwoSupported t)
    (j : Fin 4) (p : Bool) : t ≠ oldFork j p := by
  apply Tile.Construction.Return.PeriodicReturnFibres.twoSupported_ne_three t (oldFork j p) ht
    (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.xm)
    (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.yp)
    (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.zp)
  · intro h
    exact (by decide : Tile.Construction.Race.Race55Source.xm ≠
                Tile.Construction.Race.Race55Source.yp)
      ((Tile.Construction.Race.Race55Source.rot j).injective h)
  · intro h
    exact (by decide : Tile.Construction.Race.Race55Source.xm ≠
                Tile.Construction.Race.Race55Source.zp)
      ((Tile.Construction.Race.Race55Source.rot j).injective h)
  · intro h
    exact (by decide : Tile.Construction.Race.Race55Source.yp ≠
                Tile.Construction.Race.Race55Source.zp)
      ((Tile.Construction.Race.Race55Source.rot j).injective h)
  · rw [oldFork_rot_xm]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · rw [oldFork_rot_yp]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · rw [oldFork_rot_zp]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]

/-- The genuine three-supported forks use this face test instead of the
serial two-face bound. -/
theorem nonblank_zm_ne_oldFork (t : PhysicalTile 3 String) (ht : t zm ≠ none)
    (j : Fin 4) (p : Bool) : t ≠ oldFork j p := by
  intro h
  apply ht
  rw [h, oldFork_zm]

theorem frozen_odd_fork_zm (j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Return.faces .fork) zm =
      some
          (Tile.Construction.Frames.Frozen.label j
          (Tile.Construction.Prefix.Return.spell .forkIn)) := by
  rw [frozen_zm, Tile.Construction.Return.PeriodicReturnFibres.odd_fork_zm]
  rfl

theorem frozen_odd_ne_oldFork (j : Fin 4) (r : Tile.Construction.Prefix.Return.Role)
    (k : Fin 4) (p : Bool) :
    Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Return.faces r) ≠
        oldFork k p := by
  by_cases hr : r = .fork
  · subst r
    apply nonblank_zm_ne_oldFork
    rw [frozen_odd_fork_zm]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · apply twoSupported_ne_oldFork
    exact Tile.Construction.Return.PeriodicReturnFibres.twoSupported_map _
        (Tile.Construction.Frames.Frozen.label j)
      (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
      (Tile.Construction.Return.PeriodicReturnFibres.odd_serial_twoSupported r hr)

end Tile.Construction.Probe.RepairKeySupport



end

-- source: Tile.Construction.FrameZero.Base
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BStructural

open Tile.Checker.FiniteSingletonTrace

/-- Physical stock of the source union, with the same right association as
the family constructor. This exposes component provenance to the catalog. -/
theorem base_stock : base.stock =
    Tile.Construction.FrameZero.Seed.family.stock ∪
      (Tile.Construction.FrameZero.Drop.family.stock ∪
          Tile.Construction.FrameZero.Core.coreFamily.stock) := by
  simp only [base, Tile.Construction.Family.Family.stock_union]

/-- A source-base tile comes from the seed, one of the DROP writers, or the
six-component core. This membership interface does not require disjointness. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ Tile.Construction.FrameZero.Seed.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Drop.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock := by
  simp only [base_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Z10BStructural



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



end

-- source: Tile.Construction.Probe.SeamRepairTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair

/-- Directly unfold the three production replacement steps; no Delete6,
old-key installation, frame equality or stock hypothesis is required. -/
theorem seamRepairAll_fixed_of_ne (t : PhysicalTile 3 String)
    (hne : ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p) : seamRepairAll t = t := by
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true) (hne 3 false),
    seamRepair_of_ne 1 t (hne 1 true) (hne 1 false),
    seamRepair_of_ne 0 t (hne 0 true) (hne 0 false)]

end Tile.Construction.Probe.SeamRepairTransport



end

-- source: Tile.Construction.Prefix.EvenSealPrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6EPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Lo3PrefixEven

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead SpellingHead)

theorem evenSealSep (q : QueryHead) :
    prefixSep "c43-r1-Q6SEAL-even[" evenSealCut q = true := by
  cases q <;> decide

theorem directEvenSep (q : QueryHead) :
    prefixSep "c43-r1-Q6SER-direct-return-even[" directEvenCut q = true := by
  cases q <;> decide

theorem separated_prefix_ne (pre extra : String) (cut : QueryHead → Nat)
    (j k : Fin 4) (q : QueryHead) (tail : String)
    (h : prefixSep pre cut q = true) :
    Tile.Construction.Frames.Frozen.label j (pre ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  have hc : cut q < pre.toList.length ∧ cut q < q.text.toList.length ∧
      pre.toList[cut q]? ≠ q.text.toList[cut q]? := of_decide_eq_true h
  exact Tile.Construction.Odd.StationPrivateExclusion.framed_prefix_ne _ _ _ _ j k _
    hc.1 hc.2.1 hc.2.2

theorem evenSeal_ne (extra : String) (j k : Fin 4) (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j ("c43-r1-Q6SEAL-even[" ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) :=
  separated_prefix_ne _ _ evenSealCut j k q tail (evenSealSep q)

theorem launch_ne_private (j k : Fin 4) (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (sealSpell .launch) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  change Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo true .head 3))) ≠ _
  rw [QueryHead.text_eq_qprefix, String.append_assoc]
  exact Tile.Construction.Probe.PrivateExclusion.labelSpell_ne_q
    (.north (.lo true .head 3)) j k (q.qtail ++ tail)

/-- Every actual retained seal port, including the two public boundaries and
the real PROBE launch, is classified before any role or tile enumeration. -/
theorem sealSpell_ne_private (p : Tile.Construction.Prefix.SealLN.Port) (j k : Fin 4)
    (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (sealSpell p) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  cases p with
  | edge ph i =>
      have hs : sealSpell (.edge ph i) = "c43-r1-Q6SEAL-even[" ++
          ("c43-r1-edge[Q6SEAL," ++ Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++
            toString i ++ "]]") := by
        change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
          Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString i ++ "]]" = _
        rw [show ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," : String) =
          "c43-r1-Q6SEAL-even[" ++ "c43-r1-edge[Q6SEAL," from rfl]
        simp only [String.append_assoc]
      rw [hs]
      exact evenSeal_ne _ j k q tail
  | forkIn => exact evenSeal_ne "c43-r1-Q6SEAL[fork-in]]" j k q tail
  | continuePort => exact evenSeal_ne "c43-r1-Q6SEAL[continue]]" j k q tail
  | stopPort => exact evenSeal_ne "c43-r1-Q6SEAL[stop]]" j k q tail
  | originalReset =>
      obtain ⟨ha, hb, he⟩ :=
          Tile.Construction.Odd.StationPrivateExclusion.spellingHead_separates .reset q
      exact Tile.Construction.Odd.StationPrivateExclusion.framed_prefix_ne
        SpellingHead.reset.text q.text "eset-start[e,Q6SER-complete]" tail
        j k _ ha hb he
  | directReturn =>
      exact separated_prefix_ne "c43-r1-Q6SER-direct-return-even[" "to-q0]"
        directEvenCut j k q tail (directEvenSep q)
  | launch =>
      exact launch_ne_private j k q tail

/-- This is the actual production retained-role family. Its cap starts at15
and its head omits the removed final role; neither role restriction is relaxed. -/
theorem seal_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    (Tile.Construction.Frames.Frozen.family j sealFamily).fibre d
      (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Frames.Frozen.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  change ((sealTypedFaces r _).map sealSpell).map (Tile.Construction.Frames.Frozen.label j) =
      _ at he
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact sealSpell_ne_private p j k q tail he

end Tile.Construction.Prefix.Q6EPrivateExclusion



end

-- source: Tile.Construction.Probe.RepairFamilyIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RepairFamilyIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.FrameZero.ApexSeamRepair Tile.Construction.Prefix.Index

open Tile.Construction.Probe.SeamRepairTransport Tile.Construction.Probe.RepairKeySupport

/-- All source Return roles are fixed, with no restriction on the frame. -/
theorem odd_return_frozen_fixed (j : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    seamRepairAll (Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Prefix.Return.faces r)) =
      Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Return.faces r) :=
  seamRepairAll_fixed_of_ne _ (frozen_odd_ne_oldFork j r)

end Tile.Construction.Probe.RepairFamilyIdentity



end

-- source: Tile.Construction.Probe.SeamRepairPrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair Tile.Construction.Race.Race55PrivateExclusion

/-- A source fork label remains outside Q after an arbitrary extra suffix. -/
theorem sourceFork_framed_suffix_ne_q (p : Bool) (d : Direction 3)
    (extra : String) (j k : Fin 4) (tail : String) :
    (sourceFork p d).map (fun l => Tile.Construction.Frames.Frozen.label j (l ++ extra)) ≠
      some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  intro h
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Race.Race55Source.nativeTile (.fork p) d).map
      Tile.Construction.Race.Race55Source.baseSpell = some a at ha
  obtain ⟨b, _, hb⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact baseSpell_append_ne_q b extra j k tail he

/-- Exact side-zero patch and outer frame of every old deletion key. -/
theorem oldFork_ne_q (j : Fin 4) (p : Bool) (k : Fin 4)
    (d : Direction 3) (tail : String) :
    oldFork j p d ≠ some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  intro h
  rw [oldFork, Tile.Construction.Frames.Frozen.tile_apply] at h
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at h
  split_ifs at h
  · apply sourceFork_framed_suffix_ne_q p _ "#side0" j k tail
    simpa only [Option.map_map, Function.comp_def] using h
  · apply sourceFork_framed_suffix_ne_q p _ "" j k tail
    simpa only [String.append_empty] using h

/-- The actual replacement seam label is a side-tagged resetTerminal label. -/
theorem seamLabel_ne_q (s : Fin 4) (p : Bool) (k : Fin 4) (tail : String) :
    seamLabel s p ≠ Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  exact framed_spell_ne_q (s, .resetTerminal p) 2 k tail

/-- Each newFork retains old non-output faces and writes one non-Q seam face. -/
theorem newFork_ne_q (j s : Fin 4) (p : Bool) (k : Fin 4)
    (d : Direction 3) (tail : String) :
    newFork j s p d ≠ some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  intro h
  unfold newFork at h
  split_ifs at h
  · exact seamLabel_ne_q s p k tail (Option.some.inj h)
  · exact oldFork_ne_q j p k d tail h

/-- Exact query-face equivalence for one actual replacement step. -/
theorem seamRepair_q_iff (j : Fin 4) (t : PhysicalTile 3 String)
    (k : Fin 4) (d : Direction 3) (tail : String) :
    seamRepair j t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) ↔
      t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  by_cases h1 : t = oldFork j true
  · rw [seamRepair, if_pos h1, h1]
    exact iff_of_false (newFork_ne_q j (j + 2) true k d tail)
      (oldFork_ne_q j true k d tail)
  · by_cases h2 : t = oldFork j false
    · rw [seamRepair, if_neg h1, if_pos h2, h2]
      exact iff_of_false (newFork_ne_q j (j + 2) false k d tail)
        (oldFork_ne_q j false k d tail)
    · rw [seamRepair, if_neg h1, if_neg h2]

/-- The actual aggregate has precisely the steps 3, 1, then 0. -/
theorem seamRepairAll_q_iff (t : PhysicalTile 3 String)
    (k : Fin 4) (d : Direction 3) (tail : String) :
    seamRepairAll t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) ↔
      t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  simp only [seamRepairAll, seamRepair_q_iff]

/-- A tile actually carrying the queried face cannot be a replacement key. -/
theorem seamRepairAll_fixed_of_q (t : PhysicalTile 3 String)
    (k : Fin 4) (d : Direction 3) (tail : String)
    (h : t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) :
    seamRepairAll t = t := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro j p he
  exact oldFork_ne_q j p k d tail (he ▸ h)

/-- Exact physical Q-fibre equality holds for every input family, even when
other family members change under seam repair. -/
theorem repaired_q_fibre_eq (F : Tile.Construction.Family.Family String) (k : Fin 4)
    (d : Direction 3) (tail : String) :
    (F.map seamRepairAll).fibre d
      (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) =
    F.fibre d (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre, Tile.Construction.Family.Family.stock_map,
      Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, he⟩
    have huq := (seamRepairAll_q_iff u k d tail).mp he
    have hfix := seamRepairAll_fixed_of_q u k d tail huq
    rw [hfix]
    exact ⟨hu, huq⟩
  · rintro ⟨ht, he⟩
    exact ⟨⟨t, ht, seamRepairAll_fixed_of_q t k d tail he⟩, he⟩

end Tile.Construction.Probe.SeamRepairPrivateExclusion



end

-- source: Tile.Construction.Probe.ComponentsRepairedFibres
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.FrameZero.ApexSeamRepair Tile.Construction.Probe.SeamRepairPrivateExclusion

theorem frozen_union_fibre (F G : Tile.Construction.Family.Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (Tile.Construction.Frames.Frozen.family j (F.union G)).fibre d port =
      (Tile.Construction.Frames.Frozen.family j F).fibre d port ∪
        (Tile.Construction.Frames.Frozen.family j G).fibre d port := by
  simp only [Tile.Construction.Family.Family.fibre, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Family.Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- Exact source union of the repaired station and retained reset components. -/
theorem probe_components_fibre_empty (j k : Fin 4) (d : Direction 3)
    (tail : String) :
    (Tile.Construction.Frames.Frozen.family j (Tile.Construction.FrameZero.Probe.stationFamily.union
      Tile.Construction.FrameZero.Probe.resetFamily)).fibre d
      (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  rw [frozen_union_fibre,
    probeStation_fibre_empty j k d tail, probeReset_fibre_empty j k d tail,
    Finset.empty_union]

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Reset.SealDirectReturnFibres
section

set_option autoImplicit false

namespace Tile.Construction.Reset.SealDirectReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.SealLN

open Tile.Construction.Labels.SourceLabelGrammar

open Tile.Checker.TreeStock (xp)

open Tile.Construction.Prefix.WorkingReset (returnExit)

theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

theorem framed_prefix_ne_direct (pre extra : String) (j k : Fin 4)
    (n : Nat) (hp : n < pre.toList.length) (hq : n < returnExit.toList.length)
    (hc : pre.toList[n]? ≠ returnExit.toList[n]?) :
    Tile.Construction.Frames.Frozen.label j (pre ++ extra) ≠
        Tile.Construction.Frames.Frozen.label k returnExit := by
  intro h
  have he := congrArg (fun s : String => s.toList[n]?) h
  change ((pre ++ extra) ++ Tile.Construction.Frames.Frozen.suffix j).toList[n]? =
    (returnExit ++ Tile.Construction.Frames.Frozen.suffix k).toList[n]? at he
  rw [String.append_assoc, prefix_char _ _ _ hp, prefix_char _ _ _ hq] at he
  exact hc he

theorem namespace_framed_ne_direct (a : String) (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j (oddNamespace a) ≠
        Tile.Construction.Frames.Frozen.label k returnExit := by
  have hs : oddNamespace a = "c43-r1-Q6SEAL-odd[" ++ (a ++ "]") :=
    String.append_assoc
  rw [hs]
  exact framed_prefix_ne_direct _ _ j k 11 (by decide) (by decide) (by decide)

theorem originalReset_framed_ne_direct (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j (spell .originalReset) ≠
        Tile.Construction.Frames.Frozen.label k returnExit := by
  simpa only [String.append_empty] using
    framed_prefix_ne_direct (spell .originalReset) "" j k 7
      (by decide) (by decide) (by decide)

theorem launch_framed_ne_direct (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j (spell .launch) ≠
        Tile.Construction.Frames.Frozen.label k returnExit := by
  simpa only [String.append_empty] using
    framed_prefix_ne_direct (spell .launch) "" j k 7
      (by decide) (by decide) (by decide)

/-- Exact semantic port and independent-frame decoder for the patched seam. -/
theorem spell_framed_eq_direct_iff (p : Port) (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j (spell p) =
        Tile.Construction.Frames.Frozen.label k returnExit ↔
      p = .directReturn ∧ j = k := by
  constructor
  · intro h
    cases p with
    | edge ph n | forkIn | continuePort | stopPort =>
        exact False.elim (namespace_framed_ne_direct _ j k h)
    | originalReset => exact False.elim (originalReset_framed_ne_direct j k h)
    | launch => exact False.elim (launch_framed_ne_direct j k h)
    | directReturn =>
        refine ⟨rfl, ?_⟩
        have hc : Closed returnExit := rfl
        exact (frame_eq_of_unframed (Closed.unframed hc) (Closed.unframed hc) h).1
  · rintro ⟨rfl, rfl⟩
    rfl

/-- All source/query frames and directions, with the whole physical tile retained. -/
theorem mem_frozen_direct_fibre_iff (j k : Fin 4) (d : Direction 3)
    (t : PhysicalTile 3 String) :
    t ∈ (Tile.Construction.Frames.Frozen.family j family).fibre d
      (some (Tile.Construction.Frames.Frozen.label k returnExit)) ↔
      j = k ∧ d = (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow j.val)) xp ∧
        t = Tile.Construction.Frames.Frozen.tile j (faces (.cap capZero)) := by
  constructor
  · intro h
    obtain ⟨ht, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp h
    rw [Tile.Construction.Frames.Frozen.stock_family] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨r, rfl⟩ := (mem_stock_iff u).mp hu
    change ((typedFaces r ((Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow j.val)).symm d)).map spell).map
      (Tile.Construction.Frames.Frozen.label j) = some (Tile.Construction.Frames.Frozen.label k
          returnExit) at he
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨p, hp, hpa⟩ := Option.map_eq_some_iff.mp ha
    subst a
    obtain ⟨hpd, hjk⟩ := (spell_framed_eq_direct_iff p j k).mp he
    subst p
    obtain ⟨hr, hd⟩ := typed_directReturn_source r _ hp
    refine ⟨hjk, ?_, congrArg (fun r => Tile.Construction.Frames.Frozen.tile j (faces r)) hr⟩
    calc
      d = (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val))
          ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
              j.val)).symm d) :=
            ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
                j.val)).apply_symm_apply d).symm
      _ = (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val))
          xp := congrArg _ hd
  · rintro ⟨rfl, rfl, rfl⟩
    refine Tile.Construction.Family.Family.mem_fibre.mpr
        ⟨Tile.Construction.Frames.Frozen.mem_stock_image
      ((mem_stock_iff _).mpr ⟨_, rfl⟩), ?_⟩
    rw [Tile.Construction.Frames.Frozen.tile_apply, Equiv.symm_apply_apply]
    change ((typedFaces (.cap capZero) xp).map spell).map
        (Tile.Construction.Frames.Frozen.label j) = _
    rw [cap_zero_receives]
    rfl

end Tile.Construction.Reset.SealDirectReturn



end

-- source: Tile.Construction.Prefix.EvenPrivateFibres
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6EPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Lo3PrefixEven

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

theorem frozen_union_fibre (F G : Tile.Construction.Family.Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (Tile.Construction.Frames.Frozen.family j (F.union G)).fibre d port =
      (Tile.Construction.Frames.Frozen.family j F).fibre d port ∪
        (Tile.Construction.Frames.Frozen.family j G).fibre d port := by
  simp only [Tile.Construction.Family.Family.fibre, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Family.Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- Uses the production sourceFamily and all four of its real summands.
No disjointness or stock cardinality is required; both frames are independent. -/
theorem q6e_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    (sourceFamily j).fibre d (some (Tile.Construction.Frames.Frozen.label k
        (q.text ++ tail))) = ∅ := by
  unfold sourceFamily sourceBase
  rw [frozen_union_fibre,
      Tile.Construction.Head.EvenStationPrivateExclusion.evenStation_fibre_empty,
    Finset.empty_union, frozen_union_fibre, seal_fibre_empty, Finset.empty_union]
  have h := Tile.Construction.Probe.PrivateExclusion.probe_components_fibre_empty
    j k d (q.qtail ++ tail)
  simpa only [QueryHead.text_eq_qprefix, String.append_assoc] using h

/-- Every aggregate seam replacement preserves the complete physical fibre
at the four private query heads, by the checked universal Q theorem. -/
theorem repaired_q6e_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    ((sourceFamily j).map Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre d
      (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) = ∅ := by
  rw [QueryHead.text_eq_qprefix, String.append_assoc,
    Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq]
  have h := q6e_fibre_empty j k d q tail
  simpa only [QueryHead.text_eq_qprefix, String.append_assoc] using h

end Tile.Construction.Prefix.Q6EPrivateExclusion



end

-- source: Tile.Construction.Reset.ReturnSealToQ0
section

set_option autoImplicit false

namespace Tile.Construction.Reset.SealDirectReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xp)

theorem reset_namespace_ne_exit (a : String) : namespaceReset a ≠ returnExit := by
  intro h
  have he := congrArg (fun s : String => s.toList[13]?) h
  change (("c43-r1-Q6SER-working-reset[" ++ a) ++ "]").toList[13]? = _ at he
  rw [String.append_assoc, Tile.Construction.Return.PeriodicReturnFibres.prefix_char _ _ _
      (by decide)] at he
  cases he

theorem reset_first_ne_exit (p : ResetPhase) : firstLabel p ≠ returnExit := by
  cases p with
  | tail => decide
  | lowerFirst | lowerMiddle | west | head => exact reset_namespace_ne_exit _

theorem reset_final_ne_exit (p : ResetPhase) : finalLabel p ≠ returnExit := by
  cases p with
  | head => decide
  | tail | lowerFirst | lowerMiddle | west => exact reset_namespace_ne_exit _

theorem reset_faces_ne_exit (r : ResetRole) (d : Direction 3) :
    Tile.Construction.Prefix.WorkingReset.faces r d ≠ some returnExit := by
  intro h
  cases r with
  | inl pi =>
      obtain ⟨p, i⟩ := pi
      change resetTile p i d = _ at h
      unfold resetTile at h
      split_ifs at h
      all_goals first
        | exact reset_first_ne_exit p (Option.some.inj h)
        | exact reset_final_ne_exit p (Option.some.inj h)
        | exact reset_namespace_ne_exit _ (Option.some.inj h)
        | cases h
  | inr b =>
      change resetFork b d = _ at h
      unfold resetFork at h
      split_ifs at h
      all_goals first
        | exact reset_first_ne_exit _ (Option.some.inj h)
        | exact reset_namespace_ne_exit _ (Option.some.inj h)
        | cases h

theorem reset_exit_fibre_empty (d : Direction 3) :
    Tile.Construction.Prefix.WorkingReset.family.fibre d (some returnExit) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨r, rfl, he⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff d returnExit t).mp ht
  exact reset_faces_ne_exit r d he

end Tile.Construction.Reset.SealDirectReturn



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

end Tile.Construction.Family.ProbeTailOwnStrings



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

theorem return_port_head (a : Tile.Construction.Prefix.Return.Port) :
    Head (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;> ((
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

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedBaseAtWalk
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtWalk

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

/-- A closed label one of whose stems is found by evaluation. -/
theorem stemIn_of_any {Q : List String} {ℓ : String}
    (h : (Q.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn Q ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

section Probe

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

end Probe

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Tile.Construction.Family.OwnedBaseAtWalk



end

-- source: Tile.Construction.Probe.TailChainPrivatePlatform
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailChainPrivatePlatform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls Residual)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Model.Witness (R5CodeData)

/-- Appending a frozen-frame suffix preserves the private CHAIN prefix. -/
theorem framed_class (j : Fin 4) (l : String) (hl : ChainCls l) :
    ChainCls (Tile.Construction.Frames.Frozen.label j l) :=
  Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append hl
      (Tile.Construction.Frames.Frozen.suffix j)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Probe.TailChainPrivatePlatform



end

-- source: Tile.Construction.Chain.Platform
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedBaseAtWalk (stemIn_of_any)

open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads ChainCls Residual foreign_installed_free)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- Every seed/DROP stem is prefix-incomparable with every CHAIN head. -/
theorem SD_sep : ∀ p ∈ SD, Sep p chainHeads := by decide

theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    StemIn SD (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> ((
                                                                                    ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                                       String.reduceAppend])
                                                                                     repeat (first
                                                                                       | with_reducible apply StemIn.append
                                                                                       | exact stemIn_of_any (by decide))
                                                                                     done)))

theorem root_stem : StemIn SD Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact stemIn_of_any (by decide))
       done)))

/-- **Seed block**: every face label has a separated stem. -/
theorem seed_stem : ∀ τ ∈ Tile.Construction.FrameZero.Seed.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SD l := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      StemIn SD l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_stem m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_stem .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_stem)

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_stem (g : String) : StemIn SD (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ((
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact stemIn_of_any (by decide))
         done)))
  · ((
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact stemIn_of_any (by decide))
         done)))

theorem bridge_stem (g : String) (k : Nat) : StemIn SD (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact stemIn_of_any (by decide))
       done)))

theorem oldLaunch_stem : StemIn SD (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact stemIn_of_any (by decide))
       done)))

theorem portLabel_stem : StemIn SD Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact stemIn_of_any (by decide))
       done)))

theorem private_prefix_stem (g : String) : StemIn SD ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact stemIn_of_any (by decide))
       done)))

theorem old_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_stem g))
    (fun g k hg => hn (hg ▸ bridge_stem g k))
    (fun hg => hn (hg ▸ oldLaunch_stem))] at hm
  exact Finset.notMem_empty _ hm

theorem private_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.stock, ∀ (e :
    Direction 3)
    (l : String), τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_stem))
    (fun g hg => hn (hg ▸ private_prefix_stem g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block**: every face label has a separated stem. -/
theorem drop_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_stem τ h e l hl
  · exact private_stem τ h e l hl

end Drop

/-- A framed stemmed label is outside the CHAIN namespaces, in every frame. -/
theorem framed_not_chain {m : String} (h : StemIn SD m) (j : Fin 4) :
    ¬ ChainCls (Tile.Construction.Frames.Frozen.label j m) :=
  not_headIn_of_stemIn SD_sep (h.append _)

theorem chain_query {L : String} (h : ChainCls L) :
    ∃ (q : QueryHead) (tail : String), L = q.text ++ tail := by
  obtain ⟨hd, hh, t, ht⟩ := h
  have hL : L = hd ++ String.ofList t := by
    apply String.toList_injective
    rw [String.toList_append, String.toList_ofList, ht]
  simp only [chainHeads, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact ⟨.workingReset, _, hL⟩
  · exact ⟨.periodicReturn, _, hL⟩
  · exact ⟨.directReturn, _, hL⟩
  · exact ⟨.oddSeal, _, hL⟩

/-- Family decomposition of an inventory stock, at an abstract inventory (no concrete
catalogue is unified). -/
theorem fam_of_mem (I : Tile.Construction.Family.Inventory String)
    (x : PhysicalTile 3 String)
    (hx : x ∈ I.stock) : ∃ f, x ∈ (I.family f).stock :=
  Tile.Construction.Family.Inventory.mem_stock.mp hx

set_option linter.constructorNameAsVariable false in
/-- The installed-family case analysis of `platform_core`. -/
theorem family_core (k : Fin 4) (L : String) (hc : ChainCls L) (D : Direction 3)
    (x : PhysicalTile 3 String) (hxD : x D = some (Tile.Construction.Frames.Frozen.label k L))
    (fam : Tile.Construction.Labels.Inventory.r5Inventory.Fam)
    (hfam : x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family fam).stock) :
    ∃ j : Fin 4, x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Core.coreFamily).fibre D
      (some (Tile.Construction.Frames.Frozen.label k L)) := by
  have hcf : ChainCls (Tile.Construction.Frames.Frozen.label k L) :=
    Tile.Construction.Probe.TailChainPrivatePlatform.framed_class k L hc
  by_cases hr : Residual fam
  · obtain ⟨q, tail, rfl⟩ := chain_query hc
    cases fam with
    | z10b j =>
      have hmem : x ∈ ((Tile.Construction.Frames.Frozen.family j
          Tile.Construction.FrameZero.Z10BStructural.base).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [QueryHead.text_eq_qprefix, String.append_assoc,
        Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq, ← String.append_assoc,
        ← QueryHead.text_eq_qprefix] at hmem
      obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hmem
      rw [Tile.Construction.Frames.Frozen.stock_family] at hs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
      have hface := hd
      rw [Tile.Construction.Frames.Frozen.tile_apply] at hface
      obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hface
      rcases (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock y).mp hy with
          hy' | hy' | hy'
      · exact (framed_not_chain (seed_stem y hy' _ m hm) j (hml ▸ hcf)).elim
      · exact (framed_not_chain (drop_stem y hy' _ m hm) j (hml ▸ hcf)).elim
      · refine ⟨j, Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hd⟩⟩
        rw [Tile.Construction.Frames.Frozen.stock_family]
        exact Finset.mem_image_of_mem _ hy'
    | q6e j =>
      have hmem : x ∈ ((Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [Tile.Construction.Prefix.Q6EPrivateExclusion.repaired_q6e_fibre_empty] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    | f j =>
      exact (Tile.Construction.Family.FChain.f_installed_free j x hfam D _ hxD hcf).elim
    | _ => exact hr.elim
  · exact (foreign_installed_free fam hr x hfam D _ hxD hcf).elim

set_option linter.constructorNameAsVariable false in
/-- **Installed receivers of a CHAIN label are frozen-frame images of Z10B core tiles.**
Every tile of the installed platform presenting `label k L` (`L` in a CHAIN namespace) on a face
`D` is a tile of `Tile.Construction.Frames.Frozen.family j coreFamily` for some frame `j`, with the
same face. -/
theorem platform_core (k : Fin 4) (L : String) (hc : ChainCls L) (D : Direction 3)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label k L)) :
    ∃ j : Fin 4, x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Core.coreFamily).fibre D
      (some (Tile.Construction.Frames.Frozen.label k L)) := by
  obtain ⟨fam, hfam⟩ := fam_of_mem Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam x hx
  exact family_core k L hc D x hxD fam hfam

end Tile.Construction.Chain.Platform



end

-- source: Tile.Construction.Prefix.WorkingResetContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem head_ne_query {L : String} (hH : Head L) (turn : Fin 4)
    (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn L ≠ Tile.Construction.Family.F0DelayTagged.render
        (g,j) :=
  (hH.frame turn).ne_query (foreign_query_rendered μ p g hg j)

theorem head_ne_final {L : String} (hH : Head L) (turn : Fin 4)
    (a : Params) (j : Fin 4) (d : Direction 3) (lab : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,lab)) :
    Tile.Construction.Frames.Frozen.label turn L ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered lab j := by
  obtain ⟨ph,bit,first,final,hkey⟩ := key_deposit a
  rw [hkey] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply head_ne_query hH turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false,by rfl,rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply head_ne_query hH turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- No face of a new deposit tile carries a framed headed label that some U5 tile carries. -/
theorem N_no_head {L : String} (hH : Head L) (turn : Fin 4) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (Tile.Construction.Frames.Frozen.label turn L))
    (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn L) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,lab,hf,_,hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact head_ne_query hH turn a.1 a.2.1 _
      (Or.inl ⟨key a,Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a,rfl⟩) j hspell
  · have hold : y ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ hy
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      y hold dy _ hyl hfresh.symm
  · exact head_ne_final hH turn a j d lab hf hspell

theorem closed_lit {s : String} (h : Tile.Construction.Labels.SourceLabelGrammar.lastChar s =
    some ']') : Closed s := h

theorem namespaceReset_closed (l : String) : Closed (namespaceReset l) :=
  Tile.Construction.Labels.SourceLabelGrammar.lastChar_append ("c43-r1-Q6SER-working-reset[" ++ l)
      (b := "]")
    (by decide)

theorem resetEntry_closed : Closed resetEntry := closed_lit (by decide)

theorem returnEntry_closed : Closed returnEntry := closed_lit (by decide)

theorem edge_closed (p : ResetPhase) (k : Nat) : Closed (edge p k) :=
  namespaceReset_closed _

theorem firstLabel_closed (p : ResetPhase) : Closed (firstLabel p) := by
  cases p
  · exact resetEntry_closed
  all_goals exact namespaceReset_closed _

theorem finalLabel_closed (p : ResetPhase) : Closed (finalLabel p) := by
  cases p
  · exact namespaceReset_closed _
  · exact namespaceReset_closed _
  · exact namespaceReset_closed _
  · exact namespaceReset_closed _
  · exact returnEntry_closed

/-- **The faces of a serial role**: its input (first label or previous edge), its internal
output edge, or (last tile) its final label on the final direction. -/
theorem resetTile_some (p : ResetPhase) (i : Fin (points p).length) (d : Direction 3)
    (l : String) (h : resetTile p i d = some l) :
    (d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i ∧
        l = if i.val = 0 then firstLabel p else edge p (i.val - 1)) ∨
      (∃ hi : i.val + 1 < (points p).length,
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = edge p i.val) ∨
      (¬ i.val + 1 < (points p).length ∧
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = finalLabel p) := by
  by_cases hc : d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i
  · left
    refine ⟨hc, ?_⟩
    subst hc
    rw [Tile.Construction.Reset.WorkingResetGeometry.resetTile_incoming] at h
    exact (Option.some.inj h).symm
  · right
    unfold Tile.Construction.Reset.WorkingResetGeometry.incomingDir
      Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.incomingDir at hc
    unfold resetTile at h
    rw [if_neg hc] at h
    by_cases hi : i.val + 1 < (points p).length
    · rw [dif_pos hi] at h
      by_cases hn : d = Tile.Construction.Prefix.NativeReturn.toward ((points p)[i.val])
          ((points p)[i.val + 1]'hi)
      · rw [if_pos hn] at h
        refine Or.inl ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_pos hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)
    · rw [dif_neg hi] at h
      by_cases hn : d = finalDirection p
      · rw [if_pos hn] at h
        refine Or.inr ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_neg hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)

/-- **The faces of a fork**: input `xp`, outputs `zm` (lower phase entry) and `zp` (upper). -/
theorem resetFork_some (b : Bool) (d : Direction 3) (l : String) (h : resetFork b d = some l) :
    (d = xp ∧ l = namespaceReset (if b then "c43-r1-reset-tail-fork[o]"
        else "c43-r1-reset-arrive[o]")) ∨
      (d = zm ∧ l = firstLabel (if b then .lowerFirst else .lowerMiddle)) ∨
      (d = zp ∧ l = firstLabel .head) := by
  change (if d = xp then _ else if d = zm then _ else if d = zp then _ else none) = some l at h
  by_cases h1 : d = xp
  · rw [if_pos h1] at h
    exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · rw [if_neg h1] at h
    by_cases h2 : d = zm
    · rw [if_pos h2] at h
      exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
    · rw [if_neg h2] at h
      by_cases h3 : d = zp
      · rw [if_pos h3] at h
        exact Or.inr (Or.inr ⟨h3, (Option.some.inj h).symm⟩)
      · rw [if_neg h3] at h
        cases h

/-- Every face label of every working-reset role is closed. -/
theorem faces_closed (r : ResetRole) (e : Direction 3) (l : String)
    (h : faces r e = some l) : Closed l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    rcases resetTile_some a i e l h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · split
      · exact firstLabel_closed _
      · exact edge_closed _ _
    · exact edge_closed _ _
    · exact finalLabel_closed _
  | inr b =>
    rcases resetFork_some b e l h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact namespaceReset_closed _
    · exact firstLabel_closed _
    · exact firstLabel_closed _

theorem family_closed (u : PhysicalTile 3 String) (hu : u ∈ family.stock) (e : Direction 3)
    (l : String) (h : u e = some l) : Closed l := by
  obtain ⟨r, rfl, _⟩ := (mem_fibre_iff e l u).mp (Tile.Construction.Family.Family.mem_fibre.mpr
      ⟨hu, h⟩)
  exact faces_closed r e l h

theorem return_closed (u : PhysicalTile 3 String) (hu : u ∈
    Tile.Construction.Prefix.Return.family.stock)
    (e : Direction 3) (l : String) (h : u e = some l) : Closed l := by
  change u ∈ Tile.Construction.Prefix.Return.recipe.family.stock at hu
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at hu
  obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff u).mp hu
  change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell = some l at h
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Tile.Construction.Return.PeriodicReturnFibres.spell_closed p

/-- **Frame separation by closed labels.** A tile of a frozen family whose labels are all
closed, presenting a closed label framed by `k`, lies in frame `k` and is the frame image of a
source tile presenting the unframed label on the unturned face. -/
theorem frozen_closed_fibre {F : Tile.Construction.Family.Family String}
    (hF : ∀ u ∈ F.stock, ∀ e l, u e = some l → Closed l)
    {j k : Fin 4} {D : Direction 3} {L : String} (hL : Closed L)
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Frames.Frozen.family j F).fibre D
        (some (Tile.Construction.Frames.Frozen.label k L))) :
    j = k ∧ ∃ u ∈ F.fibre ((turnJ k).symm D) (some L), x =
        Tile.Construction.Frames.Frozen.tile k u := by
  obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
  rw [Tile.Construction.Frames.Frozen.stock_family] at hs
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hd
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨rfl, rfl⟩ := Tile.Construction.Labels.SourceLabelGrammar.frame_eq_of_unframed
    (Closed.unframed (hF u hu _ m hm)) (Closed.unframed hL) hml
  exact ⟨rfl, u, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu, hm⟩, rfl⟩

end Tile.Construction.Prefix.WorkingResetContact



end

-- source: Tile.Construction.Prefix.PeriodicReturnContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.PeriodicReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Prefix.WorkingResetContact (frozen_closed_fibre N_no_head return_closed)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead framed_prefix_ne)

open Tile.Construction.Prefix.WorkingReset (returnExit)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem faces_mem_base (r : Role) : faces r ∈
    Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  rw [Tile.Construction.FrameZero.Z10BStructural.mem_base_stock]
  right; right
  rw [Tile.Construction.FrameZero.Core.coreFamily]
  simp only [Tile.Construction.Family.Family.stock_union, Finset.mem_union]
  right; right; left
  have h : faces r ∈ recipe.family.stock := by
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock]
    exact (mem_stock_iff _).mpr ⟨r, rfl⟩
  exact h

theorem mem_of_family (I : Tile.Construction.Family.Inventory String) (f : I.Fam)
    (x : PhysicalTile 3 String) (h : x ∈ (I.family f).stock) : x ∈ I.stock :=
  Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f, h⟩

/-- **Every framed periodic-return role is an installed U5 tile.** -/
theorem frame_mem_U5 (turn : Fin 4) (r : Role) :
    frameRole turn r ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have h : frameRole turn r ∈ ((Tile.Construction.Frames.Frozen.family turn
      Tile.Construction.FrameZero.Z10BStructural.base).map
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock := by
    rw [Tile.Construction.Family.Family.stock_map]
    refine Finset.mem_image.mpr ⟨Tile.Construction.Frames.Frozen.tile turn (faces r), ?_,
      Tile.Construction.Probe.RepairFamilyIdentity.odd_return_frozen_fixed turn r⟩
    rw [Tile.Construction.Frames.Frozen.stock_family]
    exact Finset.mem_image_of_mem _ (faces_mem_base r)
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  exact mem_of_family (Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
    Tile.Construction.Labels.Inventory.r5Inventory) (Tile.Construction.Labels.Inventory.Fam.z10b
        turn) _ h

theorem frozen_union_fibre (F G : Tile.Construction.Family.Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (Tile.Construction.Frames.Frozen.family j (F.union G)).fibre d port =
      (Tile.Construction.Frames.Frozen.family j F).fibre d port ∪
        (Tile.Construction.Frames.Frozen.family j G).fibre d port := by
  simp only [Tile.Construction.Family.Family.fibre, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Family.Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- The direct-return exit inside a frozen frame of the Z10B core, received on the turned
`xp` face: only the seal cap, in the query frame. -/
theorem core_exit_recv {j k : Fin 4} {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Core.coreFamily).fibre (turnJ k xp)
      (some (Tile.Construction.Frames.Frozen.label k returnExit))) :
    x = Tile.Construction.Frames.Frozen.tile k capTile := by
  have hq : returnExit = QueryHead.directReturn.text ++ "to-q0]" := rfl
  have hQ : returnExit = "c43-r1-Q" ++ "6SER-direct-return[to-q0]" := rfl
  unfold Tile.Construction.FrameZero.Core.coreFamily at hx
  simp only [frozen_union_fibre, Finset.mem_union] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  · rw [hq, Tile.Construction.Odd.StationPrivateExclusion.oddStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · obtain ⟨_, u, hu, _⟩ :=
      frozen_closed_fibre Tile.Construction.Prefix.WorkingResetContact.family_closed
      (Tile.Construction.Prefix.WorkingResetContact.closed_lit (by decide)) hx
    rw [Tile.Construction.Reset.SealDirectReturn.reset_exit_fibre_empty] at hu
    exact absurd hu (Finset.notMem_empty _)
  · obtain ⟨_, u, hu, _⟩ := frozen_closed_fibre return_closed
      (Tile.Construction.Prefix.WorkingResetContact.closed_lit (by decide)) hx
    rw [Equiv.symm_apply_apply, show returnExit = spell .toQ0 from rfl,
      Tile.Construction.Return.PeriodicReturnFibres.family_fibre_eq,
      Tile.Construction.Return.PeriodicReturnFibres.toQ0_forward_stock_empty] at hu
    exact absurd hu (Finset.notMem_empty _)
  · obtain ⟨rfl, _, rfl⟩ := (Tile.Construction.Reset.SealDirectReturn.mem_frozen_direct_fibre_iff j
      k _ x).mp hx
    rfl
  · rw [hQ, Tile.Construction.Probe.PrivateExclusion.probeStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · rw [hQ, Tile.Construction.Probe.PrivateExclusion.probeReset_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)

theorem frame_face (turn : Fin 4) (r : Role) (d : Direction 3) (p : Port)
    (h : typedFaces r d = some p) :
    frameRole turn r (turnJ turn d) = some (Tile.Construction.Frames.Frozen.label turn
        (spell p)) := by
  rw [frameRole, tile_face]
  change ((typedFaces r d).map spell).map _ = _
  rw [h]; rfl

theorem terminalLast_face : typedFaces terminalLast xm = some .toQ0 := by decide

/-- Every U* receiver of the framed direct-return exit is the framed seal cap. -/
theorem star_exit_recv_proof (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn xm).opposite = some (Tile.Construction.Frames.Frozen.label turn
        returnExit)) :
    x = Tile.Construction.Frames.Frozen.tile turn capTile := by
  rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · obtain ⟨j, hj⟩ := Tile.Construction.Chain.Platform.platform_core turn returnExit
      (Tile.Construction.Family.ProbeTailOwnStrings.headIn_of_any (by decide)) _ x hold hf
    rw [← turnJ_opp, show xm.opposite = xp from rfl] at hj
    exact core_exit_recv hj
  · exfalso
    exact N_no_head (Tile.Construction.Passes.Delay.DepositPrefixForeign.return_port_head .toQ0)
        turn _
      (frame_mem_U5 turn terminalLast) _ (frame_face turn terminalLast xm .toQ0 terminalLast_face)
      x hnew _ hf

end Tile.Construction.Prefix.PeriodicReturnContact



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.PeriodicReturnContact in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Prefix.Return in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Passes.Delay.DepositRepairStock in
open Tile.Construction.Labels.SourceLabelGrammar (Closed) in
open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls) in
open Tile.Construction.Odd.StationPrivateExclusion (QueryHead) in
open Tile.Construction.Prefix.WorkingReset (returnExit) in
theorem solution :
    ∀ (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn xm).opposite = some (Tile.Construction.Frames.Frozen.label turn
        returnExit)),
    x = Tile.Construction.Frames.Frozen.tile turn capTile :=
  @Tile.Construction.Prefix.PeriodicReturnContact.star_exit_recv_proof
end
