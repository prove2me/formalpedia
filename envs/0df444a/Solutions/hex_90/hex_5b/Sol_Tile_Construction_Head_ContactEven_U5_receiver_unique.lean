-- Prove2me | solution 1 for Tile.Construction.Head.ContactEven.U5_receiver_unique
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T18:16:05.639527+00:00
-- url     : https://prove2.me/submissions/62cb3375-558a-4d01-9a6c-29b8e2d06026

import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Theorems.hex_1b.hex_6c.Thm_Tile_Construction_Family_OwnedFamGroupB_stitch_source_stem
import Theorems.hex_b9.hex_7a.Thm_Tile_Construction_Prefix_EvenSourceLabels_base_closed
import Definitions.hex_b9.hex_b8.Def_Tile_Construction_Head_EvenHeadInstalled
import Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
import Theorems.hex_d5.hex_92.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_reset_port_headIn
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Theorems.hex_5b.hex_cc.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_probe_headIn
import Theorems.hex_ee.hex_01.Thm_Tile_Construction_Family_OwnedPresent_oddPresents
import Theorems.hex_f5.hex_1f.Thm_Tile_Construction_Family_OwnedFamRet_ret_grammar
import Theorems.hex_47.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupA_fan_grammar
import Theorems.hex_2a.hex_51.Thm_Tile_Construction_Family_OwnedFamGroupB_race55_grammar
import Theorems.hex_23.hex_ed.Thm_Tile_Construction_Family_OwnedFamCbp_cbp_grammar
import Theorems.hex_11.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupB_seed_grammar
import Theorems.hex_e0.hex_6b.Thm_Tile_Construction_Family_OwnedFamGroupA_originSeal_grammar
import Theorems.hex_8f.hex_d2.Thm_Tile_Construction_Family_ProbeTailOwnForeign_drp_grammar
import Theorems.hex_8c.hex_4d.Thm_Tile_Construction_Family_OwnedFamGroupA_leg_grammar
import Theorems.hex_59.hex_2d.Thm_Tile_Construction_Family_OwnedFamRet_retSide_grammar
import Theorems.hex_f5.hex_9e.Thm_Tile_Construction_Family_OwnedFamGroupA_originGate_grammar
import Theorems.hex_39.hex_41.Thm_Tile_Construction_Head_ContactEven_F_no_receiver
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
import Init.Core
import Init.Data.Char.Basic
import Init.Data.List.Basic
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
import Mathlib.Data.String.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Mathlib.Tactic
import Init.Data.List.Sublist
import Init.GetElem
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Computability.Primrec.List
import Std.Data.String.ToNat
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.List.BasicAux
import Init.Data.Nat.Lemmas
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Util
import Mathlib.Data.Finset.Filter
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Init.Data.List.Lemmas
import Lean
import Mathlib.Data.List.Infix
import Lean.Elab.Tactic
import Init.Data.Nat.Internal.Linear
import Mathlib.Data.Finset.Empty
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Zip
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.Vector.Basic
import Init.System.IO
import Init.WFExtrinsicFix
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
import Mathlib.Data.Finset.SDiff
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
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Ext
import Init.Tactics
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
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
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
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
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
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

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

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

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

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

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Labels.CDprime
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank serial faces come from one of the two specified pairs. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Classify both serial endpoints or an internal edge by the independent grammar. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | c i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | cont i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | fork =>
    simp only [sourceFaces] at h
    split_ifs at h with h₁ h₂ h₃ <;>
      simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]
  | stop =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PortFace]

end Tile.Construction.Labels.CDprime



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem family_gen_zero (F : Tile.Construction.Family.Family String) (i : F.Index) :
    (family (0 : Fin 4) F).gen i = F.gen i := by
  simp [family, Tile.Construction.Family.Family.map]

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

-- source: Tile.Construction.Labels.CDprimeSourceSpell
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeSourceSpell

open Tile.ATAM Tile.Geometry

open Tile.Construction.Labels.CDprime

/-- A source face satisfies the independent direction/port grammar after
rendering. The proof eliminates a single optional face, not a stock. -/
theorem stringFamily_faceLabelsIn : stringFamily.FaceLabelsIn baseAllows := by
  intro r d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, sourceFaces_portFace r d p hp, hs⟩

end Tile.Construction.Labels.CDprimeSourceSpell



end

-- source: Tile.Construction.Family.OriginE
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OriginEProbeData

theorem probeRace_eq (j : Fin 4) : probeRace j = taggedFamily.map (rotate j) := by
  unfold probeRace
  rfl

theorem retCd_eq (j : Fin 4) : retCd j =
    (Tile.Construction.Family.OriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map
        (rotate j) := by
  unfold retCd
  rfl

end Tile.Construction.Family.OriginE



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

end Tile.Construction.Family.OwnedFrame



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

-- source: Tile.Construction.Prefix.OddFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

/-- String stock membership retains a source-role witness. This makes no
injectivity claim about label spelling or physical tile identity. -/
theorem mem_stringFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stringFamily.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3) (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece true s b ∧ physicalSpell a = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨i, rfl⟩
    rcases (mem_stationFamily_stock_iff (stationTile i)).mp
        (Tile.Construction.Family.Family.gen_mem_stock stationFamily i) with ⟨s, b, q, hmem⟩
    exact ⟨s, b, q, stationTile i, hmem, rfl⟩
  · rintro ⟨s, b, q, a, hmem, rfl⟩
    obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp
      ((mem_stationFamily_stock_iff a).mpr ⟨s, b, q, hmem⟩)
    exact ⟨i, by
      change physicalSpell (stationFamily.gen i) = physicalSpell a
      exact congrArg physicalSpell hi⟩

end Tile.Construction.Prefix.OddFamily



end

-- source: Tile.Construction.Prefix.Decrement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Decrement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

/-- The direct-even repair and odd reader both retain the raw HEAD interfaces. -/
theorem reader_eq_raw (p b : Bool) : reader p b = rawTile p .head b .lu := by
  funext e
  cases p <;> simp [reader, Tile.Construction.Prefix.EvenStation.reader, readerTile,
    Tile.Construction.Prefix.Transition.hasTail]

/-- The even literal key is the restored direct-even HEAD reader. -/
theorem even_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[0] = family.gen (0 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- The odd literal key is the native odd HEAD reader. -/
theorem odd_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[1] = family.gen (1 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- Reindex each of the two installed keys by its semantic reader role.
This is a two-constructor unfolding, not a stock or codebook certificate. -/
theorem installed_reindex (i : Tile.Construction.Family.FamiliesSmall.q6dFamily.Index) :
    ∃ r : Fin 2, Tile.Construction.Family.FamiliesSmall.q6dFamily.gen i = family.gen r := by
  have hi := i.property
  change i.val ∈ Tile.Construction.Family.FamiliesSmall.q6dKeys.toFinset at hi
  simp only [List.mem_toFinset, Tile.Construction.Family.FamiliesSmall.q6dKeys, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi
  · exact ⟨0, hi.trans even_key⟩
  · exact ⟨1, hi.trans odd_key⟩

end Tile.Construction.Prefix.Decrement



end

-- source: Tile.Construction.FrameZero.Probe
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Probe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact retained source-role provenance for the reset component. -/
theorem mem_reset_stock (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔ ∃ r : Tile.Construction.Prefix.ProbeResetLN.Role,
      keepReset r = true ∧ Tile.Construction.Prefix.ProbeResetLN.faces r = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨⟨r, hr⟩, ht⟩

end Tile.Construction.FrameZero.Probe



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

end Tile.Construction.FrameZero.Drop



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

-- source: Tile.Construction.Head.EvenHeadExtras
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadExtras

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- For an odd PROBE LN label, the parity character already separates the query.
For an even one, constructor elimination exposes the fixed `P` in PROBE6;
no legal-prefix values or finite state catalogue are enumerated. -/
theorem probe_ln_append_ne_q (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (i : Fin 2) (tail : String) :
    Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.ln p s i)) ++ tail ≠ q := by
  cases p with
  | false =>
      cases s <;> intro he
      all_goals
        have hc := congrArg (fun a : String => a.toList[34]?) he
        dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.northPortSpell,
          Tile.Construction.Prefix.ProbeReader.northBase,
          Tile.Construction.Prefix.ProbeReader.stateSpell,
          Tile.Construction.Prefix.ProbeReader.paritySpell,
          Tile.Construction.Prefix.ProbeState.sourceName,
          labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          Tile.Construction.Prefix.State.sourceName] at hc
        simpa [String.toList_append] using hc
  | true =>
      intro he
      have hc := congrArg (fun a : String => a.toList[29]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        Tile.Construction.Prefix.ProbeReader.stateSpell,
        Tile.Construction.Prefix.ProbeReader.paritySpell,
        labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
        Tile.Construction.Prefix.State.sourceName] at hc
      simpa [String.toList_append] using hc

/-- Every PROBE north constructor has a source-prefix witness separating it
from the query, even after an arbitrary suffix has been appended. -/
theorem probe_north_append_ne_q (n : Tile.Construction.Prefix.ProbeReader.NorthPort)
    (tail : String) :
    Tile.Construction.Prefix.ProbeReader.labelSpell (.north n) ++ tail ≠ q := by
  cases n with
  | ln p s i => exact probe_ln_append_ne_q p s i tail
  | lo p s level =>
      intro he
      have hc := congrArg (fun a : String => a.toList[27]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc
  | bridge tr number outgoing =>
      intro he
      have hc := congrArg (fun a : String => a.toList[22]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[26]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- The appended form is needed for the actual side-zero repair. -/
theorem probe_label_append_ne_q (l : Tile.Construction.Prefix.ProbeReader.Label)
    (tail : String) : Tile.Construction.Prefix.ProbeReader.labelSpell l ++ tail ≠ q := by
  cases l with
  | north n => exact probe_north_append_ne_q n tail
  | guide p s port =>
      cases port <;> intro he
      all_goals
        have hc := congrArg (fun a : String => a.toList[7]?) he
        dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.guidePortSpell,
          labelSpell, northPortSpell, northBase] at hc
        simpa [String.toList_append] using hc
  | resetStart p key =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- Every unrepaired semantic PROBE label excludes even HEAD LN0. -/
theorem probe_label_ne_q (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Tile.Construction.Prefix.ProbeReader.labelSpell l ≠ q := by
  simpa using probe_label_append_ne_q l ""

theorem probe_physical_no_q
    (a : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeReader.physicalSpell a e ≠ some q := by
  intro hf
  change (a e).map Tile.Construction.Prefix.ProbeReader.labelSpell = some q at hf
  obtain ⟨l, _, hl⟩ := Option.map_eq_some_iff.mp hf
  exact probe_label_ne_q l hl

theorem probe_physical_append_no_q
    (a : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label)
    (e : Direction 3) (tail : String) :
    (Tile.Construction.Prefix.ProbeReader.physicalSpell a e).map (· ++ tail) ≠ some q := by
  intro hf
  obtain ⟨s, hs, hq⟩ := Option.map_eq_some_iff.mp hf
  change (a e).map Tile.Construction.Prefix.ProbeReader.labelSpell = some s at hs
  obtain ⟨l, _, hl⟩ := Option.map_eq_some_iff.mp hs
  exact probe_label_append_ne_q l tail
    ((congrArg (fun text : String => text ++ tail) hl).trans hq)

/-- The actual repair keeps the original labels or appends the side-zero suffix;
its Boolean role selector need not be evaluated. -/
theorem probe_repair_no_q
    (a : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) (e : Direction 3) :
    Tile.Construction.FrameZero.Probe.repair (Tile.Construction.Prefix.ProbeReader.physicalSpell a)
        e ≠
      some q := by
  intro hf
  unfold Tile.Construction.FrameZero.Probe.repair at hf
  split_ifs at hf
  · unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at hf
    split_ifs at hf
    · exact probe_physical_append_no_q a yp "#side0" hf
    · exact probe_physical_no_q a e hf
  · exact probe_physical_no_q a e hf

/-- All faces of the actual repaired PROBE station source exclude the query. -/
theorem probe_station_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
      (Tile.Construction.Prefix.ProbeFamily.stationTile i)) e ≠ some q
  exact probe_repair_no_q (Tile.Construction.Prefix.ProbeFamily.stationTile i) e

/-- Every source seal port is private seal/reset syntax or a PROBE launch. -/
theorem seal_spell_ne_q (p : Tile.Construction.Prefix.SealLN.Port) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p ≠ q := by
  cases p with
  | launch => exact probe_label_ne_q (.north (.lo true .head 3))
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
        Tile.Construction.Prefix.Stitch.resetEntry, Tile.Construction.Prefix.Stitch.returnExit,
        q, labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- All faces of the retained actual Q6E source seal exclude the query. -/
theorem seal_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  intro hf
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r e).map
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell = some q at hf
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hf
  exact seal_spell_ne_q p hp

/-- Reset grammar exclusion is independent of the retained-role selector. -/
theorem reset_spell_ne_q (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Tile.Construction.Prefix.ProbeResetLN.spell p ≠ q := by
  cases p with
  | launch parity => exact probe_label_ne_q (.north (.lo (!parity) .head 3))
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
        q, labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- All faces of the actual retained PROBE reset source exclude the query. -/
theorem probe_reset_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  intro hf
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r.1 e).map
    Tile.Construction.Prefix.ProbeResetLN.spell = some q at hf
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hf
  exact reset_spell_ne_q p hp

end Tile.Construction.Head.EvenHeadExtras



end

-- source: Tile.Construction.Head.EvenHeadStation
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

attribute [local irreducible] Tile.Construction.Family.Family.stock
    Tile.Construction.Family.Inventory.stock

/-- Observe a literal prefix without reducing its arbitrary suffix. -/
theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

/-- Associate the fixed query prefix before observing any character. -/
theorem query_prefix :
    query = "c43-r1-north[north17[base,ln[" ++
      (paritySpell false ++ "," ++ stateSpell false .head ++ "," ++
        toString (0 : Fin 2).val ++ "]" ++ "]]") := by
  change (("c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell false ++ "," ++ stateSpell false .head ++ "," ++
      toString (0 : Fin 2).val ++ "]")) ++ "]]") = _
  rw [show "c43-r1-north[north17[base,ln[" =
    "c43-r1-north[north17[base," ++ "ln[" from rfl]
  simp only [String.append_assoc]

theorem query_char0 : query.toList[0]? = some 'c' := by
  rw [query_prefix,
    prefix_char 0 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

theorem query_char7 : query.toList[7]? = some 'n' := by
  rw [query_prefix,
    prefix_char 7 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

theorem query_char22 : query.toList[22]? = some 'a' := by
  rw [query_prefix,
    prefix_char 22 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

theorem query_char27 : query.toList[27]? = some 'n' := by
  rw [query_prefix,
    prefix_char 27 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

theorem prefix_ne_query (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length)
    (hne : pre.toList[k]? ≠ query.toList[k]?) : pre ++ tail ≠ query := by
  intro he
  have hc := congrArg (fun text : String => text.toList[k]?) he
  rw [prefix_char k pre tail hk] at hc
  exact hne hc

theorem wrapped_ne_query (l : Label) :
    labelSpell (.downDown l) ≠ query := by
  change (("z9-down[z9-down[" ++ labelSpell l) ++ "]]") ≠ query
  simpa only [String.append_assoc] using
    prefix_ne_query 0 "z9-down[z9-down[" (labelSpell l ++ "]]")
      (by simp) (by rw [query_char0]; simp)

/-- Constructor-prefix separation is independent of every state/index payload. -/
theorem noLN_label_ne_query (l : Label) (h : lnKey l = none) :
    Tile.Construction.Prefix.EvenStation.evenSpell l ≠ query := by
  cases l with
  | north n =>
    cases n with
    | ln p s i => cases h
    | lo p s n =>
      change (("c43-r1-north[north17[base," ++ ("lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "," ++ toString n ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "lo[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | bi p s =>
      change (("c43-r1-north[north17[base," ++ ("bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "bi[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | cp p s =>
      change (("c43-r1-north[north17[base," ++ ("cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "cp[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | branch p s b =>
      change (("c43-r1-north[north17[base," ++ ("branch[" ++ paritySpell p ++ "," ++
          stateSpell p s ++ "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "branch[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | q p s b =>
      change (("c43-r1-north[north17[base," ++ ("q[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "q[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | d p s b =>
      change (("c43-r1-north[north17[base," ++ ("d[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "d[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | sa p s b =>
      change (("c43-r1-north[north17[base," ++ ("sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "sa[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | store tr edge =>
      change (("c43-r1-north[north17[base," ++ ("store[" ++ transitionSpell tr ++ "," ++
          storeEdgeSpell edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "store[")
          (transitionSpell tr ++ "," ++ storeEdgeSpell edge ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | northPath tr edge =>
      change (("c43-r1-north[north17[base," ++ ("np[" ++ transitionSpell tr ++ "," ++
          toString edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "np[")
          (transitionSpell tr ++ "," ++ toString edge ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | evenJog tr edge =>
      change (("c43-r1-north[north17[base," ++ ("even-jog[" ++ transitionSpell tr ++ "," ++
          toString edge.val ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "even-jog[")
          (transitionSpell tr ++ "," ++ toString edge.val ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | evenDrop tr edge =>
      change (("c43-r1-north[north17[base," ++ ("even-drop[" ++ transitionSpell tr ++ "," ++
          toString edge.val ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "even-drop[")
          (transitionSpell tr ++ "," ++ toString edge.val ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | oddRepair tr edge =>
      change (("c43-r1-north[north17[base," ++ ("odd-repair[" ++ transitionSpell tr ++ "," ++
          toString edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "odd-repair[")
          (transitionSpell tr ++ "," ++ toString edge ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | returnPath tr edge =>
      change (("c43-r1-north[north17[base," ++ ("return[" ++ transitionSpell tr ++ "," ++
          toString edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "return[")
          (transitionSpell tr ++ "," ++ toString edge ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | bridge tr number outgoing =>
      change ("c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 22 "c43-r1-north[north17[bridge,"
          (transitionSpell tr ++ "," ++ toString number.val ++ "," ++
            (if outgoing then "out" else "in") ++ "]]")
          (by simp) (by rw [query_char22]; simp)
  | downDown l => exact wrapped_ne_query l
  | guide p s port =>
    cases port with
    | entrance =>
      change ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 7 "c43-r1-guide-in[" (paritySpell p ++ "," ++ sourceName s ++ "]")
          (by simp) (by rw [query_char7]; simp)
    | edge i =>
      change ("c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          toString i.val ++ "]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 7 "c43-r1-edge[guide," (paritySpell p ++ "," ++ sourceName s ++ "," ++
            toString i.val ++ "]")
          (by simp) (by rw [query_char7]; simp)
    | fork =>
      change ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 7 "c43-r1-guide-fork[" (paritySpell p ++ "," ++ sourceName s ++ "]")
          (by simp) (by rw [query_char7]; simp)
  | entryRoute =>
    change "c43-r1-Q6SER[entry-route]" ≠ query
    simpa only [String.append_empty] using
      prefix_ne_query 7 "c43-r1-Q6SER[entry-route]" ""
        (by simp) (by rw [query_char7]; simp)
  | resetStart p key =>
    change ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-reset-start[" (paritySpell p ++ "," ++ resetKeySpell key ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | doubleIn p s b =>
    change ("c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
        bitSpell b ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-Q6SER-double-in[" (paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | doubleOut p s b =>
    change ("c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
        bitSpell b ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-Q6SER-double-out[" (paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | doubleEdge p s b i =>
    change ("c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
        bitSpell b ++ "," ++ toString i.val ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-edge[Q6SER,double-store,"
          (paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "," ++ toString i.val ++
          "]")
        (by simp) (by rw [query_char7]; simp)
  | markIn p s =>
    change ("c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s .entrance ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-Q6SEAL-mark[" (guidePortSpell p s .entrance ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | markEdge p s i =>
    change ("c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++ "," ++ toString i ++
        "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-edge[Q6SEAL,mark," (guidePortSpell p s .entrance ++ "," ++
          toString i ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | backwriteIn =>
    change "c43-r1-Q6SER[backwrite,e,in]" ≠ query
    simpa only [String.append_empty] using
      prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,in]" ""
        (by simp) (by rw [query_char7]; simp)
  | backwriteEdge i =>
    change ("c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-edge[Q6SER,backwrite,o," (toString i.val ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | backwriteResume =>
    change "c43-r1-Q6SER[backwrite,e,resume]" ≠ query
    simpa only [String.append_empty] using
      prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,resume]" ""
        (by simp) (by rw [query_char7]; simp)

theorem noLN_port_ne_query (g : Option Label) (h : g.bind lnKey = none) :
    g.map Tile.Construction.Prefix.EvenStation.evenSpell ≠ some query := by
  intro hf
  obtain ⟨l, hg, hl⟩ := Option.map_eq_some_iff.mp hf
  have hk : lnKey l = none := by simpa only [hg, Option.bind_some] using h
  exact noLN_label_ne_query l hk hl

theorem noLN_tile_ne_query (t : PhysicalTile 3 Label) (h : NoLN t)
    (e : Direction 3) : Tile.Construction.Prefix.EvenStation.spellTile t e ≠ some query :=
  noLN_port_ne_query (t e) (h e)

theorem wrap_noLN (s : State) (t : PhysicalTile 3 Label)
    (h : NoLN t) : NoLN (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, lnKey] using h e
  · exact h e

theorem northRun_noLN (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    NoLN (northRunTile false s b i) := by
  intro e
  unfold northRunTile tile2
  split_ifs <;> rfl

theorem rawStore_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ rawStorePiece false s b) : NoLN t := by
  have hh : ∀ a ∈ rawStorePiece false s b, NoLN a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | (intro a ha; exact False.elim (List.not_mem_nil ha))
      | (intro i hi; exact northRun_noLN s b i)
      | (intro e
         try simp only [startTile, bridgeStartTile, northCornerTile, northRunTile,
           Bool.false_eq_true, ↓reduceIte, tile2]
         split_ifs <;> rfl)
  exact hh (q,t) hm

theorem shiftedStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (shiftedStoreTile false s b q t) := by
  intro e
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h e

theorem nativeStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeStoreTile false s b q t) := by
  intro e
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedStore_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece false s b) :
    NoLN (nativeStoreTile false s b q t) := by
  apply nativeStoreTile_noLN
  obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_flatMap.mp h
  have ht := rawStore_noLN s b q0 t0 hm
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      intro e
      simp only [storeBridge, tile2]
      split_ifs <;> rfl
    · rcases he with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noLN s b q0 t0 ht
  · rcases he with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noLN s b q0 t0 ht

theorem double_noLN (s : State) (b : Bool) (i : Fin 28) :
    NoLN (Tile.Construction.Prefix.EvenStation.doubleTile s b i) := by
  intro e
  unfold Tile.Construction.Prefix.EvenStation.doubleTile
  split_ifs <;> rfl

theorem returnTile_noLN (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoLN (shiftedReturnTile false s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeReturnTile false s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedReturn_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece false s b) :
    NoLN (nativeReturnTile false s b q t) := by
  apply nativeReturnTile_noLN
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      exact returnTile_noLN s b i
    · rcases he with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases he with ⟨rfl,rfl⟩
    exact returnTile_noLN s b i

theorem shiftedLo_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail false s b) :
    NoLN (nativeLoTile false s b q t) := by
  have hn : NoLN t := by
    simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      intro e
      simp only [tile2]
      split_ifs <;> rfl
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noLN s t hn e

theorem marker_noLN (s : State) (i : Fin 90) :
    NoLN (markerTile false s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem guide_noLN (s : State) (b : Bool)
    (q : Position 3) (i : Fin 63) :
    NoLN (firstGuideTile false s b q (guideTile false (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noLN (s : State) (b : Bool) :
    NoLN (forkTile false s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

/-- Reindex the real even source before looking at physical label equality. -/
theorem native_reader_or_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Tile.Construction.Prefix.EvenStation.native s b) :
    (∃ r : Role, t = Tile.Construction.Prefix.EvenStation.reader s b r) ∨ NoLN t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    exact Or.inl ⟨r, (congrArg Prod.snd he).symm⟩
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedStore_source_noLN s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noLN s b i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noLN s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noLN s b q0 t0 hm

theorem backwriteIn_ne_query :
    Tile.Construction.Prefix.EvenStation.backwriteIn ≠ query := by
  change "c43-r1-Q6SER[backwrite,e,in]" ≠ query
  simpa only [String.append_empty] using
    prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,in]" ""
      (by simp) (by rw [query_char7]; simp)

theorem backwriteResume_ne_query :
    Tile.Construction.Prefix.EvenStation.backwriteResume ≠ query := by
  change "c43-r1-Q6SER[backwrite,e,resume]" ≠ query
  simpa only [String.append_empty] using
    prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,resume]" ""
      (by simp) (by rw [query_char7]; simp)

theorem backwriteEdge_ne_query (i : Nat) :
    Tile.Construction.Prefix.EvenStation.backwriteEdge i ≠ query := by
  change ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]") ≠ query
  simpa only [String.append_assoc] using
    prefix_ne_query 7 "c43-r1-edge[Q6SER,backwrite,e," (toString i ++ "]")
      (by simp) (by rw [query_char7]; simp)

theorem detour_no_query (i : Fin Tile.Construction.Prefix.EvenStation.detour.length)
    (e : Direction 3) : Tile.Construction.Prefix.EvenStation.detourTile i e ≠ some query := by
  intro hf
  unfold Tile.Construction.Prefix.EvenStation.detourTile at hf
  beta_reduce at hf
  split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
  all_goals first
    | exact backwriteIn_ne_query hf
    | exact backwriteEdge_ne_query _ hf
    | exact backwriteResume_ne_query hf

theorem station_query_reader (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q,t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (hf : t xm = some query) :
    ∃ r : Role, t = Tile.Construction.Prefix.EvenStation.spellTile
      (Tile.Construction.Prefix.EvenStation.reader s b r) := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩,hsource,he⟩ := List.mem_map.mp hm
    cases he
    rcases List.mem_append.mp hsource with hn | hn
    · rcases native_reader_or_noLN s b q0 t0 hn with ⟨r,hr⟩ | hn
      · exact ⟨r, congrArg Tile.Construction.Prefix.EvenStation.spellTile hr⟩
      · exact False.elim (noLN_tile_ne_query t0 hn xm hf)
    · split_ifs at hn
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hn
        cases he
        exact False.elim (noLN_tile_ne_query _ (marker_noLN (step s b).2 i) xm hf)
      · simp at hn
  · split_ifs at hm
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
      cases he
      exact False.elim (detour_no_query i xm hf)
    · simp at hm
  · obtain ⟨⟨q0,t0⟩,hsource,he⟩ := List.mem_map.mp hm
    cases he
    rcases List.mem_append.mp hsource with hg | hg
    · obtain ⟨⟨q1,t1⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0
      cases he
      exact False.elim (noLN_tile_ne_query _ (guide_noLN s b _ i) xm hf)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      cases hg
      exact False.elim (noLN_tile_ne_query _ (fork_noLN s b) xm hf)

/-- All non-LN/PB reader roles avoid LN even after the direct-even LU fix. -/
theorem reader_xm_key (s : State) (b : Bool) (r : Role) :
    ((Tile.Construction.Prefix.EvenStation.reader s b r) xm).bind lnKey =
      match r with
      | .ln => some (false,s,0)
      | .pb => some (false,s,1)
      | _ => none := by
  cases r <;> cases b
  all_goals
    by_cases hs : s = .head
    · subst s
      simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, rawTile, hasTail, lnKey,
        xm, xp, ym, yp, zm, zp]
    · cases ht : hasTail s <;>
        simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, rawTile, hs, ht, lnKey,
          xm, xp, ym, yp, zm, zp]

theorem ln_render (s : State) (i : Fin 2) :
    labelSpell (.north (.ln false s i)) =
      lnStem s ++ ("," ++ toString i.val ++ "]]]") := by
  change
    (("c43-r1-north[north17[base," ++
      ("ln[" ++ paritySpell false ++ "," ++ stateSpell false s ++ "," ++
        toString i.val ++ "]")) ++ "]]") =
      ("c43-r1-north[north17[base," ++
        ("ln[" ++ paritySpell false ++ "," ++ stateSpell false s)) ++
          ("," ++ toString i.val ++ "]]]")
  rw [show "]]]" = "]" ++ "]]" from rfl]
  simp only [String.append_assoc]

theorem ln_one_ne_query (s : State) :
    labelSpell (.north (.ln false s 1)) ≠ query := by
  intro h
  change labelSpell (.north (.ln false s 1)) =
    labelSpell (.north (.ln false .head 0)) at h
  rw [ln_render, ln_render] at h
  have hc := congrArg (fun a : String => a.toList.reverse[3]?) h
  simp only [String.toList_append, List.reverse_append] at hc
  change (some '1' : Option Char) = some '0' at hc
  have hn := congrArg Char.toNat (Option.some.inj hc)
  change (49 : Nat) = 48 at hn
  cases hn

theorem pb_no_query (s : State) (b : Bool) :
    Tile.Construction.Prefix.EvenStation.spellTile (Tile.Construction.Prefix.EvenStation.reader s
        b .pb) xm ≠
      some query := by
  intro hf
  cases ht : hasTail s <;>
    simp [Tile.Construction.Prefix.EvenStation.spellTile,
        Tile.Construction.Prefix.EvenStation.reader,
      readerTile, rawTile, Tile.Construction.Prefix.EvenStation.evenSpell, ht, xm, xp, zm] at hf
  · exact ln_one_ne_query s hf
  · exact wrapped_ne_query _ hf

theorem reader_query_role (s : State) (b : Bool) (r : Role)
    (hf : Tile.Construction.Prefix.EvenStation.spellTile
      (Tile.Construction.Prefix.EvenStation.reader s b r) xm = some query) : r = .ln := by
  cases r <;> first
    | rfl
    | exact False.elim (pb_no_query s b hf)
    | exact False.elim (noLN_port_ne_query _ (by rw [reader_xm_key]) hf)

theorem ln_physical_of_input (s : State) (b : Bool)
    (hf : Tile.Construction.Prefix.EvenStation.spellTile
      (Tile.Construction.Prefix.EvenStation.reader s b .ln) xm = some query) :
    Tile.Construction.Prefix.EvenStation.spellTile
      (Tile.Construction.Prefix.EvenStation.reader s b .ln) = receiver := by
  cases ht : hasTail s
  · have he : labelSpell (.north (.ln false s 0)) =
        labelSpell (.north (.ln false .head 0)) := by
      simpa [Tile.Construction.Prefix.EvenStation.spellTile,
          Tile.Construction.Prefix.EvenStation.reader,
        readerTile, rawTile, Tile.Construction.Prefix.EvenStation.evenSpell, query, ht, xm, xp, zm]
        using hf
    rw [ln_render, ln_render] at he
    have hs : lnStem s = lnStem .head := (String.append_left_inj _).mp he
    funext e
    by_cases hx : e = xm <;> by_cases hp : e = xp <;>
      simp_all [receiver, Tile.Construction.Prefix.EvenStation.spellTile,
        Tile.Construction.Prefix.EvenStation.reader, readerTile, rawTile,
        Tile.Construction.Prefix.EvenStation.evenSpell, hasTail, ht, ln_render, xm, xp, zm]
  · have he : labelSpell (.downDown (.north (.ln false s 0))) = query := by
      simpa [Tile.Construction.Prefix.EvenStation.spellTile,
          Tile.Construction.Prefix.EvenStation.reader,
        readerTile, rawTile, Tile.Construction.Prefix.EvenStation.evenSpell, ht, xm, xp, zm]
        using hf
    exact False.elim (wrapped_ne_query _ he)

/-- Source membership retains station, bit, and actual placement before quotienting. -/
theorem mem_station_iff (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.EvenStation.family.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3),
        (q,t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  constructor
  · rintro ⟨i,rfl⟩
    let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
    exact ⟨i.1.1, i.1.2, cell.1, List.getElem_mem i.2.isLt⟩
  · rintro ⟨s,b,q,hm⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
    refine ⟨⟨(s,b), ⟨i,hi⟩⟩, ?_⟩
    exact congrArg Prod.snd he

theorem receiver_unique (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (hf : t xm = some query) : t = receiver := by
  obtain ⟨s,b,q,hm⟩ := (mem_station_iff t).mp ht
  obtain ⟨r,hr⟩ := station_query_reader s b q t hm hf
  rw [hr] at hf ⊢
  have hrole := reader_query_role s b r hf
  subst r
  exact ln_physical_of_input s b hf

theorem receiver_input : receiver xm = some query := by
  rfl

theorem receiver_member : receiver ∈ Tile.Construction.Prefix.EvenStation.family.stock := by
  apply (mem_station_iff receiver).mpr
  refine ⟨.head, false, readerPos false .ln, ?_⟩
  have hr : (readerPos false .ln, Tile.Construction.Prefix.EvenStation.reader .head false .ln) ∈
      Tile.Construction.Prefix.EvenStation.native .head false := by
    simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append]
    apply Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inl
    exact List.mem_map.mpr ⟨.ln, by simp, rfl⟩
  have hn : (readerPos false .ln, Tile.Construction.Prefix.EvenStation.reader .head false .ln) ∈
      Tile.Construction.Prefix.EvenStation.native .head false ++
        (if hasTail .head then markerPiece false (step .head false).2 else []) :=
    List.mem_append_left _ hr
  have hs : (readerPos false .ln, receiver) ∈
      (Tile.Construction.Prefix.EvenStation.native .head false ++
        (if hasTail .head then markerPiece false (step .head false).2 else [])).map
          (fun (q,t) => (q,Tile.Construction.Prefix.EvenStation.spellTile t)) :=
    List.mem_map.mpr ⟨_, hn, rfl⟩
  unfold Tile.Construction.Prefix.EvenStation.stationPiece
  exact List.mem_append_left _ (List.mem_append_left _ hs)

/-- Full local xm fibre in the actual source-role even station. -/
theorem station_fibre :
    Tile.Construction.Prefix.EvenStation.family.fibre xm (some query) = {receiver} := by
  ext t
  constructor
  · intro ht
    obtain ⟨hm,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    exact Finset.mem_singleton.mpr (receiver_unique t hm hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact Tile.Construction.Family.Family.mem_fibre.mpr ⟨receiver_member, receiver_input⟩

end Tile.Construction.Head.EvenHeadStation



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Passes.Lift.SpellChars (nameChars)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- A face of a repaired tile is a face of the tile, or its `yp` face tagged `#side0`. -/
theorem repair_face (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ ∃ ℓ0, t Tile.Checker.TreeStock.yp = some ℓ0 ∧ ℓ = ℓ0 ++ "#side0" := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h
    · obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨ℓ0, h0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

end Tile.Construction.Prefix.PrefixeTypedProbe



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

theorem digit_ne_zero {j : Fin 4} (hj : j ≠ 0) : digit j ≠ '0' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_injective {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) (h : digit j = digit j') :
    j = j' := by
  fin_cases j <;> fin_cases j'
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hj' | exact absurd h (by decide)

theorem Shaped.ne_digit {ℓ : String} (h : Shaped ℓ) {j : Fin 4} (hj : j ≠ 0) :
    lastChar ℓ ≠ some (digit j) := by
  intro hd
  rcases h with hc | hc
  · exact digit_ne_rbracket hj (Option.some.inj (hd.symm.trans hc))
  · exact digit_ne_zero hj (Option.some.inj (hd.symm.trans hc))

theorem Shaped.unframed {m : String} (h : Shaped m) : Unframed m := by
  intro j hj ℓ hm
  exact h.ne_digit hj (by rw [hm, lastChar_label hj])

theorem Closed.unframed {m : String} (h : Closed m) : Unframed m :=
  Shaped.unframed (Or.inl h)

theorem unframed_of_closed_or_side {ℓ : String} (h : Closed ℓ ∨ ∃ a, ℓ = a ++ "#side0") :
    Unframed ℓ := by
  rcases h with h | ⟨a, rfl⟩
  · exact Closed.unframed h
  · refine Shaped.unframed (Or.inr ?_)
    rw [lastChar_append _ (by decide)]
    rfl

/-- **A closed source label framed in any frame never equals a non-closed source label framed
in a nonzero frame.** -/
theorem label_ne_of_closed {j j' : Fin 4} (hj' : j' ≠ 0) {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' ≠ some ']') : label j ℓ ≠ label j' ℓ' := by
  intro h
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj : j = 0
  · subst hj
    rw [Tile.Construction.Frames.Frozen.label_zero] at h
    have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
    exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
  · have h1 : some (digit j) = some (digit j') := by
      rw [← lastChar_label hj, ← lastChar_label hj', h]
    have hjj := digit_injective hj hj' (Option.some.inj h1)
    subst hjj
    have hℓℓ := Tile.Construction.Frames.Frozen.label_injective j h
    subst hℓℓ
    exact hℓ' hℓ0

/-- A closed source label framed in any frame never equals a `0`-terminated source label framed
in any frame. -/
theorem label_ne_of_closed_zero {j j' : Fin 4} {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' = some '0') : label j ℓ ≠ label j' ℓ' := by
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero]
    intro h
    by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at h
      subst h
      exact absurd (hℓ0.symm.trans hℓ') (by decide)
    · have h1 : lastChar (label j ℓ) = some '0' := by rw [h, hℓ']
      rw [lastChar_label hj] at h1
      exact digit_ne_zero hj (Option.some.inj h1)
  · exact label_ne_of_closed hj' hℓ (by rw [hℓ']; decide)

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnFibre
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (oldFork seamLabel outputDir Delete6)

open Tile.Construction.FrameZero.ApexSeamRepair (seamFork seamRepairAll)

open Tile.Construction.Frames.Frozen (label suffix tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

theorem tile_turn (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turn j e) = (t e).map (label j) := by
  change (t ((turn j).symm (turn j e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem turn_opp (j : Fin 4) (e : Direction 3) : turn j e.opposite = (turn j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem mem_installed_iff (F : Tile.Construction.Family.Family String) (x : PhysicalTile 3 String) :
    x ∈ (installed F).stock ↔ ∃ y ∈ F.stock, seamRepairAll y = x := by
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- An installed tile is a surviving v7g tile of the family, or the seam key that replaced an
old fork of the family (as `Tile.Construction.Family.ExemptWorld.mem_installed_family_cases`). -/
theorem mem_installed_cases {F : Tile.Construction.Family.Family String} {x : PhysicalTile 3 String}
    (hx : x ∈ (installed F).stock) :
    (x ∈ F.stock ∧ ¬ Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = seamFork j p ∧ oldFork j p ∈ F.stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_iff F x).1 hx
  by_cases hd : Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

/-- The output face of an old fork carries the framed side-zero reset-terminal label. -/
theorem oldFork_output (j : Fin 4) (p : Bool) :
    oldFork j p (outputDir j) = some (label j (sideZeroLabel p)) := by
  unfold oldFork outputDir
  rw [tile_turn]
  rfl

theorem lastChar_sideZero (p : Bool) : lastChar (sideZeroLabel p) = some '0' := by
  rw [lastChar_append _ (by decide)]
  rfl

/-- The seam label is the frame-`2` image of a side-tagged (not closed) source label. -/
theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    seamLabel s p = label 2 (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) := rfl

theorem lastChar_seamSpell (s : Fin 4) (p : Bool) :
    lastChar (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) ≠ some ']' := by
  change lastChar (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
      ("#side" ++ toString s.val)) ≠ _
  rw [lastChar_append _ (by fin_cases s <;> decide)]
  fin_cases s <;> decide

/-- A seam fork's output face never carries a closed framed label. -/
theorem seamFork_output_ne (j'' : Fin 4) (p : Bool) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) :
    seamFork j'' p (outputDir j'') ≠ some (label j ℓ) := by
  rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output, seamLabel_eq]
  intro h
  exact label_ne_of_closed (by decide) hℓ (lastChar_seamSpell _ p) (Option.some.inj h).symm

/-- **The installed tile presents the framed label on the turned face** (a closed label is never
on the replaced output face of an old fork). -/
theorem inst_face (j : Fin 4) (u : PhysicalTile 3 String) (e0 : Direction 3) (ℓ : String)
    (hℓ : Closed ℓ) (hu : u e0 = some ℓ) :
    seamRepairAll (tile j u) (turn j e0) = some (label j ℓ) := by
  by_cases hdel : Delete6 (tile j u)
  · obtain ⟨j'', p, -, hold⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdel
    rw [hold, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
    by_cases hout : turn j e0 = outputDir j''
    · exfalso
      have h1 : tile j u (turn j e0) = some (label j ℓ) := by
        rw [tile_turn, hu]
        rfl
      rw [hout, hold, oldFork_output] at h1
      exact label_ne_of_closed_zero hℓ (lastChar_sideZero p) (Option.some.inj h1).symm
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hold,
        tile_turn, hu]
      rfl
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hdel, tile_turn,
      hu]
    rfl

/-- **A framed source tile presents a framed class label only in its own frame.** -/
theorem framed_frame_eq {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Shaped ℓ) (hℓc : Cls ℓ)
    {d : Direction 3} (h : tile j' y d = some (label j ℓ)) : j' = j := by
  by_contra hjj
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero] at hml
    have hj : j ≠ 0 := fun h0 => hjj h0.symm
    have hcm : Cls m := by
      rw [hml]
      exact hCls _ _ hℓc
    exact hcls y hy _ m hm hcm j hj ℓ hml
  · by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at hml
      have h1 : lastChar ℓ = some (digit j') := by rw [← hml, lastChar_label hj']
      exact hℓ.ne_digit hj' h1
    · have h1 : some (digit j') = some (digit j) := by
        rw [← lastChar_label hj', ← lastChar_label hj, hml]
      exact hjj (digit_injective hj' hj (Option.some.inj h1))

/-- **Receivers in a frozen-frame family at a framed closed class label come from the same frame
and the frame-zero face.** -/
theorem framed_recv {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) (hℓc : Cls ℓ)
    {d0 : Direction 3} (h : tile j' y (turn j d0) = some (label j ℓ)) :
    j' = j ∧ y d0 = some ℓ := by
  have hjj := framed_frame_eq hy hCls hcls (Or.inl hℓ) hℓc h
  subst hjj
  refine ⟨rfl, ?_⟩
  rw [tile_turn] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  rw [hm, Tile.Construction.Frames.Frozen.label_injective j' hml]

/-- **The installed fibre of a frozen-frame family at a framed closed class label.**  In the
frame of the label it is the installation image of the frame-zero fibre; in every other frame it
is empty.  `hk` identifies the v7g family `F` as the frame-`j'` image of the frame-zero family
`F0`; `hcls` says the class labels of `F0` are unframed; `hside` that the side-zero
reset-terminal tag of the old forks is in the class (it is read on the output face of a seam
fork of another frame). -/
theorem recv_frame (F0 F : Tile.Construction.Family.Family String) (j' : Fin 4)
    (hk : F.stock = F0.stock.image (tile j'))
    (Cls : String → Prop) (hCls : ∀ a b, Cls a → Cls (a ++ b)) (hcls : ClassShaped F0 Cls)
    (hside : ∀ p, Cls (sideZeroLabel p))
    (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hℓc : Cls ℓ) (d0 : Direction 3) :
    Recv F (turn j d0) (label j ℓ) =
      if j' = j then (F0.fibre d0 (some ℓ)).image (fun y => seamRepairAll (tile j y)) else ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxs, hxd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
    rcases mem_installed_cases hxs with ⟨hold, hnd⟩ | ⟨j'', p, -, rfl, hold⟩
    · rw [hk] at hold
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hold
      obtain ⟨rfl, hyd⟩ := framed_recv hy hCls hcls hℓ hℓc hxd
      rw [if_pos rfl]
      refine Finset.mem_image.mpr ⟨y, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, hyd⟩, ?_⟩
      exact Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hnd
    · rw [hk] at hold
      obtain ⟨y0, hy0, hy0e⟩ := Finset.mem_image.mp hold
      -- the old fork of frame `j''` is the frame-`j'` image of `y0`: so `j' = j''`
      have hfr : j' = j'' := by
        have hout : tile j' y0 (turn j'' Tile.Construction.Race.Race55Source.yp) =
            some (label j'' (sideZeroLabel p)) := by
          rw [hy0e]
          exact oldFork_output j'' p
        exact framed_frame_eq hy0 hCls hcls (Or.inr (lastChar_sideZero p)) (hside p) hout
      subst hfr
      by_cases hout : turn j d0 = outputDir j'
      · rw [hout] at hxd
        exact absurd hxd (seamFork_output_ne j' p hℓ)
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hy0e]
          at hxd
        obtain ⟨rfl, hyd⟩ := framed_recv hy0 hCls hcls hℓ hℓc hxd
        rw [if_pos rfl]
        refine Finset.mem_image.mpr ⟨y0, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy0, hyd⟩,
            ?_⟩
        rw [hy0e, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
  · intro hx
    by_cases hjj : j' = j
    · subst hjj
      rw [if_pos rfl] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy, hyd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
      refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, inst_face j' y d0 ℓ hℓ hyd⟩
      refine (mem_installed_iff F _).mpr ⟨tile j' y, ?_, rfl⟩
      rw [hk]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · rw [if_neg hjj] at hx
      exact absurd hx (Finset.notMem_empty _)

/-- **Every label of the structural Q6E source is unframed** (closed or side-zero tagged,
`Tile.Construction.Prefix.EvenSourceLabels.base_closed`). -/
theorem classShaped_q6e (Cls : String → Prop) :
    ClassShaped Tile.Construction.Prefix.Lo3PrefixEven.sourceBase Cls :=
  fun y hy d m hm _ =>
      unframed_of_closed_or_side (Tile.Construction.Prefix.EvenSourceLabels.base_closed y hy d m hm)

end Tile.Construction.FrameZero.ProbeTailOwnFibre



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnClass
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre (sideZeroLabel)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- **Every face label of the repaired PROBE station family is in the class.** -/
theorem station_headIn (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : P5Cls ℓ := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (physicalSpell (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d = some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨ℓ0, h', rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact probe_headIn l
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact (probe_headIn l).append _

/-- **Every face label of the retained PROBE reset family is in the class.** -/
theorem reset_headIn (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : P5Cls ℓ := by
  obtain ⟨r, -, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact reset_port_headIn p

end Tile.Construction.FrameZero.ProbeTailOwnClass



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Gates
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Gates

open Tile.ATAM Tile.Geometry

/-- Source-key faces contain only the RET input and the frame-selected BF wire. -/
theorem source_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey j e = some l) :
    l = "c43-r1-RET:ret[D,gate]" ∨ l = Tile.Construction.Frames.FrozenBgate.bfLaunch j := by
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey Tile.Construction.Family.FamiliesSmall.mk
      at h
  split_ifs at h <;> simp_all

/-- Physical rotation preserves the source grammar while adding its frame suffix. -/
theorem frameKey_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) : allows j e l := by
  change (Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  cases hs : Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    rcases source_sound j _ s hs with rfl | rfl
    · exact Or.inl hl.symm
    · exact Or.inr hl.symm

/-- Soundness for every frame of the source-shaped BGATE constructor. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgate.sourceKey j := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change Tile.Construction.Frames.Frozen.tile j i.val e = some l at h
  rw [hi] at h
  exact frameKey_sound j e l h

/-- The frame-zero catalog branch obeys the same two-production grammar. -/
theorem zero_sound : Tile.Construction.Family.FamiliesSmall.bgateFamily.FaceLabelsIn
    (allows 0) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.FamiliesSmall.bgateKey := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  have hs := source_sound 0 e l h
  simpa [allows] using hs

/-- All sixteen side/outer-frame gate instances share one source proof. -/
theorem side_sound (side outer : Fin 4) :
    (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
        (sideAllows side outer) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgateSides.key side outer := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  unfold Tile.Construction.Frames.FrozenBgateSides.key at h
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer
  · exact Or.inl ⟨he, (Option.some.inj (by simpa [he] using h)).symm⟩
  · exact Or.inr ⟨he, frameKey_sound _ e l (by simpa [he] using h)⟩

/-- The installed BGATE entry uses the literal source at zero and the framed
source elsewhere; both obey the same parameterized grammar. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)).FaceLabelsIn (allows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using zero_sound
  · rw [if_neg hj]
    exact sound j

/-- The installed side-gate entries are exactly the source-shaped constructors. -/
theorem installed_side_sound (side outer : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side outer)).FaceLabelsIn
      (sideAllows side outer) := by
  change (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
      (sideAllows side outer)
  exact side_sound side outer

end Tile.Construction.Labels.LabelOwnershipR1Gates



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch

open Tile.ATAM Tile.Geometry

/-- Each canonical physical splice index has a source role, so its occupied
faces satisfy the constructor grammar even after physical deduplication. -/
theorem source_sound :
    Tile.Construction.Prefix.Stitch.family.FaceLabelsIn sourceAllows := by
  intro i e l h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Stitch.recipe.gen_surjective i
  change Tile.Construction.Prefix.Stitch.recipe.gen i e = some l at h
  rw [← hr] at h
  cases r with
  | workingReset p k => exact Or.inl ⟨p, k, h⟩
  | resetFork b => exact Or.inr (Or.inl ⟨b, h⟩)
  | periodicReturn r => exact Or.inr (Or.inr (Or.inl ⟨r, h⟩))
  | capReentry => exact Or.inr (Or.inr (Or.inr h))

/-- All source-generated frame images satisfy the rotated constructor grammar. -/
theorem frame_sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Stitch.family.gen i) e =
      some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Prefix.Stitch.family.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, source_sound i _ s hs, hl.symm⟩

/-- The installed family uses the direct structural source at frame zero and
its physical frame images at frames one through three. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch j)).FaceLabelsIn
        (allows j) := by
  change (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
    else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    intro i e l h
    have h0 := frame_sound (0 : Fin 4) i e l
    apply h0
    simpa [Tile.Construction.Frames.FrozenFamilies.frame,
        Tile.Construction.Frames.FrozenFamilies.source,
      Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simpa [hj] using frame_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch



end

-- source: Tile.Construction.Labels.LabelOwnershipR1FrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1FrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Each source generator satisfies its own face-indexed emission grammar. -/
theorem emits_sound (F : Tile.Construction.Family.Family String) :
    F.FaceLabelsIn (Emits F) := by
  intro i e l h
  exact ⟨i, h⟩

/-- A source union emits on a face through one of its two summands. -/
theorem union_sound (F G : Tile.Construction.Family.Family String)
    (P Q : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun e l => P e l ∨ Q e l) := by
  intro i e l h
  cases i with
  | inl i => exact Or.inl (hF i e l h)
  | inr i => exact Or.inr (hG i e l h)

/-- The complete structural base obeys the seed/DROP/core grammar. This
follows the source union constructor, without a stock or codebook check. -/
theorem base_sound : Tile.Construction.FrameZero.Z10BStructural.base.FaceLabelsIn sourceAllows := by
  exact union_sound _ _ _ _ (emits_sound _)
    (union_sound _ _ _ _ (emits_sound _) (emits_sound _))

/-- Every installed frame obeys the transported source grammar. The proof
inverts the option map on one generator face, without inspecting stock. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).FaceLabelsIn (allows j) := by
  intro i e l h
  change (Tile.Construction.FrameZero.Z10BStructural.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  obtain ⟨a, ha, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, base_sound i _ a ha, hl⟩

end Tile.Construction.Labels.LabelOwnershipR1FrameZero



end

-- source: Tile.Construction.Head.EvenHeadPrefixEven
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadPrefixEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Head.EvenHeadStation

attribute [local irreducible] Tile.Construction.Family.Family.stock
    Tile.Construction.Family.Inventory.stock

theorem fibre_empty_of_no_query (F : Tile.Construction.Family.Family String)
    (h : ∀ (t : PhysicalTile 3 String), t ∈ F.stock → t xm ≠ some query) :
    F.fibre xm (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hm,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  exact h t hm hf

theorem seal_fibre_empty :
    Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _ (fun t ht => Tile.Construction.Head.EvenHeadExtras.seal_no_q t ht xm)

theorem probe_station_fibre_empty :
    Tile.Construction.FrameZero.Probe.stationFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _
    (fun t ht => Tile.Construction.Head.EvenHeadExtras.probe_station_no_q t ht xm)

theorem probe_reset_fibre_empty :
    Tile.Construction.FrameZero.Probe.resetFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _
    (fun t ht => Tile.Construction.Head.EvenHeadExtras.probe_reset_no_q t ht xm)

/-- Exact full local receiver fibre, including every actual source summand. -/
theorem sourceBase_fibre :
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre xm (some query) = {receiver} := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.fibre_union,
    station_fibre, seal_fibre_empty, probe_station_fibre_empty,
    probe_reset_fibre_empty, Finset.union_empty]

end Tile.Construction.Head.EvenHeadPrefixEven



end

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem not_cover_of_three {α : Type} (t : PhysicalTile 3 α)
    (h3 : ThreePorts t) : ¬ PortCover t := by
  rintro ⟨u,v,h⟩
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h3
  rcases h a ha with hau | hav <;>
    rcases h b hb with hbu | hbv <;>
    rcases h c hc with hcu | hcv <;> simp_all

theorem map_ne_none {α β : Type} (f : α → β) (o : Option α) :
    o.map f ≠ none ↔ o ≠ none := by cases o <;> simp

theorem three_lift {α β : Type} (f : α → β) (t : PhysicalTile 3 α)
    (h : ThreePorts t) : ThreePorts (GlueLift.liftTile f t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨a,b,c,hab,hac,hbc,(map_ne_none f _).mpr ha,
    (map_ne_none f _).mpr hb,(map_ne_none f _).mpr hc⟩

theorem three_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : ThreePorts t) :
    ThreePorts (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  refine ⟨π a,π b,π c,fun h => hab (π.injective h),
    fun h => hac (π.injective h),fun h => hbc (π.injective h),?_,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using ha
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hb
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hc

/-- The three source fork ports are distinct for every symbolic parity. -/
theorem nativeFork_three (p : Bool) : ThreePorts (Tile.Construction.Race.Race55Source.nativeTile
    (.fork p)) := by
  refine ⟨Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Tile.Construction.Race.Race55Source.nativeTile,
      Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp]

theorem sideZeroFork_three (t : PhysicalTile 3 String) (h : ThreePorts t) :
    ThreePorts (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  have hs (d : Direction 3) : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d ≠ none ↔
      t d ≠ none := by
    by_cases hd : d = yp <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,hd,
        map_ne_none]
  exact ⟨a,b,c,hab,hac,hbc,(hs a).mpr ha,(hs b).mpr hb,(hs c).mpr hc⟩

/-- All actual P5-deleted fork functions retain three ports after framing. -/
theorem oldFork_three (j : Fin 4) (p : Bool) :
    ThreePorts (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  apply three_image
  apply sideZeroFork_three
  apply three_lift
  exact nativeFork_three p

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Probe.TailOwnPlatform
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailOwnPlatform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zp)

open Tile.Construction.FrameZero.ApexSeamRepair (seamRepairAll)

open Tile.Construction.Frames.Frozen (label tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnBase

theorem q6e_stock (j' : Fin 4) :
    (Inv.family (.q6e j')).stock = Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock.image
        (tile j') := by
  change
      (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase).stock = _
  exact Tile.Construction.Frames.Frozen.stock_family _ _

end Tile.Construction.Probe.TailOwnPlatform



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

/-- `rlab` always renders in the restart namespace: it is `lab` applied to
`"c43-r1-" ++ family`, so its value is literally `"c43-r1-"` followed by the
rest of the render, for every family name and argument list. -/
theorem rlab_prefix (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args =
      "c43-r1-" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- `Tile.Construction.Labels.SourceSpell.pfx driver` applied to a value that already carries the
restart root renders `"c43-r1-" ++ driver ++ ":"` followed by that value's own
tail, read off the literal 7-character length of `"c43-r1-"`. -/
theorem pfx_of_append (driver tail : String) :
    Tile.Construction.Labels.SourceSpell.pfx driver ("c43-r1-" ++ tail) = "c43-r1-" ++ driver ++
        ":" ++ tail := by
  have hstarts : ("c43-r1-" ++ tail).startsWith "c43-r1-" = true := by
    simp [String.startsWith_string_iff]
  unfold Tile.Construction.Labels.SourceSpell.pfx
  rw [if_pos hstarts, String.toList_append]
  have h7 : ("c43-r1-" : String).toList.length = 7 := by decide
  rw [List.drop_left' h7, String.ofList_toList]

/-- Every frame-zero CDPRIME face spells `"c43-r1-RET:" ++ rest` for some
`rest`: `Tile.Construction.Labels.SourceSpell.pfx "RET" base` strips `base`'s own `"c43-r1-"` and
replaces it, and every CDPRIME base (a `walker.chain`/`rlab` render) carries
that root. -/
theorem cdprime_base_prefix (p : Tile.Construction.Labels.CDprime.Port) :
    ∃ rest, Tile.Construction.Labels.CDprimeSourceSpell.spell p = "c43-r1-RET:" ++ rest := by
  have hconv : ∀ rest : String, "c43-r1-" ++ "RET" ++ ":" ++ rest = "c43-r1-RET:" ++ rest := by
    intro rest; congr 1
  have hmain : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab fam
          args) =
        "c43-r1-RET:" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
    intro fam args
    rw [rlab_prefix, pfx_of_append, hconv]
  cases p with
  | konn => exact ⟨_, hmain "ret" ["konn"]⟩
  | cEdge i => exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.c.tupleText,
      toString i.val]⟩
  | dEntry => exact ⟨_, hmain "ret" ["D", "entry"]⟩
  | dCont => exact ⟨_, hmain "ret" ["D", "cont"]⟩
  | dStop => exact ⟨_, hmain "ret" ["D", "stop"]⟩
  | contEdge i =>
      exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.dcont.tupleText,
      toString i.val]⟩
  | dGate => exact ⟨_, hmain "ret" ["D", "gate"]⟩

theorem fup_labelName_prefix (side : Fin 4) (k : Fin 7888) :
    ∃ rest, Tile.Construction.Passes.Fup.String.labelName side k = "c43-r1-F" ++ rest := by
  have hFUP : "c43-r1-FUP" = "c43-r1-F" ++ "UP" := by decide
  have hFAN : "c43-r1-FAN" = "c43-r1-F" ++ "AN" := by decide
  unfold Tile.Construction.Passes.Fup.String.labelName
  split_ifs
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[e,e:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanEven Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[o,o:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"UP" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG k, ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fupPrefix
    rw [hFUP]; simp only [String.append_assoc]

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Family.ExemptWorld
section

set_option autoImplicit false

namespace Tile.Construction.Family.ExemptWorld

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.Construction.Probe.SpellFaithful3

section Local

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Local

section Native

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Simulation (CanonicalTargetCode)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

variable {La : Type} [DecidableEq La]

/-- **Installed family stock**: the image of the v7g family stock under `seamRepairAll`. -/
theorem mem_installed_family_iff (k : Tile.Construction.Labels.Inventory.r5Inventory.Fam)
    (x : PhysicalTile 3 String) :
    x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock ↔
      ∃ y ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock,
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll y = x := by
  change x ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family k).map
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock ↔ _
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- **An installed family tile is a surviving v7g tile of the same family, or the seam key that
replaced an old fork of that family.** -/
theorem mem_installed_family_cases {k : Tile.Construction.Labels.Inventory.r5Inventory.Fam}
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock) :
    (x ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock ∧
        ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p ∧
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p ∈
          (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_family_iff k x).1 hx
  by_cases hd : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

open Tile.Construction.Passes.Tdn.StructJ (globSys t0Tile entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (routeSys mem_stockR)

end Native

end Tile.Construction.Family.ExemptWorld



end

-- source: Tile.Construction.Family.OwnedTdnCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Family.ExemptWorld (OwnedX)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG globSys t0Tile)

open Tile.Construction.Passes.Tdn.RouteJ (GR stockR routeSys)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- A property of labels on every face of an installed family tile, from the same property on
the v7g family and on the output labels of the seam keys replacing its old forks. -/
theorem installed_faces_of_old (k : Inv.Fam) (P : String → Prop)
    (hold : ∀ x ∈ (Inv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ)
    (hseam : ∀ j p, j ≠ 2 → P (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    ∀ x ∈ (InstInv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ := by
  intro x hx d ℓ hxd
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, hj, rfl, hold'⟩
  · exact hold x hx' d ℓ hxd
  · by_cases hd : d = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
    · subst hd
      rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at hxd
      cases hxd
      exact hseam j p hj
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p d hd] at hxd
      exact hold _ hold' d ℓ hxd

end Tile.Construction.Family.OwnedTdnCore



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- Freeness of the installed family from freeness of the v7g family and of the seam output
labels of the P5 fork replacement
(`Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old`). -/
theorem free_installed_of_old (Ns : String → Prop) (k : Inv.Fam)
    (hold : Free Ns (Inv.family k))
    (hseam : ∀ j p, j ≠ 2 → ¬ Ns (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    Free Ns (InstInv.family k) :=
  Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old k (fun ℓ => ¬ Ns ℓ) hold hseam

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

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

theorem stemGrammar_of_gen {P : List String} {F : Family String}
    (h : ∀ (i : F.Index) (e : Direction 3) (l : String), F.gen i e = some l → StemIn P l) :
    StemGrammar P F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

theorem stemGrammar_of_faceLabelsIn {P : List String} {F : Family String}
    (h : F.FaceLabelsIn (fun _ ℓ => StemIn P ℓ)) : StemGrammar P F :=
  stemGrammar_of_gen h

/-- **The disjointness table entry**: a family whose stems all separate from the heads `H` is
free of the namespace `HeadIn H`.  The separation is a decidable literal fact. -/
theorem free_of_stemGrammar {H P : List String} {F : Family String} (hG : StemGrammar P F)
    (hsep : ∀ p ∈ P, Sep p H) : Free (HeadIn H) F :=
  fun x hx d ℓ hℓ => not_headIn_of_stemIn hsep (hG x hx d ℓ hℓ)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.OwnedCore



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

/-- A frozen frame only appends its suffix. -/
theorem stemIn_frame {P : List String} {ℓ : String} (h : StemIn P ℓ) (j : Fin 4) :
    StemIn P (Tile.Construction.Frames.Frozen.label j ℓ) :=
  h.append _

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

/-- **Installed freeness from a v7g stem grammar.** -/
theorem free_installed_of_grammar {H P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p H)
    (hseam : ∀ p ∈ seamStems, Sep p H) : Free (HeadIn H) (InstInv.family k) :=
  free_installed_of_old (HeadIn H) k (free_of_stemGrammar hG hsep)
    (fun j p _ => not_headIn_of_stemIn hseam (seam_grammar (j + 2) p))

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedFamGroupA
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupA

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

theorem grammar_of_gen {P : List String} {k : Fam} (h : Gen P k) :
    StemGrammar P (Inv.family k) :=
  stemGrammar_of_faceLabelsIn h

theorem gates_allows_stem (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1Gates.allows j e l) : StemIn gateStems l := by
  rcases h with hl | hl
  · exact stemIn_head (Tile.Construction.Frames.Frozen.suffix j) (by rw [hl]; rfl)
  · have hl' : l = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ Tile.Construction.Frames.Frozen.suffix
              j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact stemIn_tail (stemIn_head _ hl')

theorem bgate_gen (j : Fin 4) : Gen gateStems (.bgate j) := by
  intro i e l h
  exact gates_allows_stem j e l (Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i
      e l h)

theorem bgateSide_gen (side outer : Fin 4) : Gen gateSideStems (.bgateSide side outer) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e l h with
      ⟨_, hl⟩ | ⟨_, hl⟩
  · have hl' : l = "c43-r1-ret[D,gate]#side" ++
        (toString side.val ++ Tile.Construction.Frames.Frozen.suffix outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      exact String.append_assoc ..
    exact stemIn_head _ hl'
  · exact stemIn_tail (gates_allows_stem _ e l hl)

theorem cdprime_gen (j : Fin 4) : Gen cdprimeStems (.cdprime j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some x =>
    have hl : Tile.Construction.Frames.Frozen.label j x = l := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x
        hs
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem fup_gen (side : Fin 4) : Gen fupStems (.fup side) := by
  unfold Gen
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn _
  rw [show Tile.Construction.Passes.Fup.String.family side =
      Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.sourceFamily side) from rfl,
    show Tile.Construction.Passes.Fup.String.sourceFamily side =
      Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)) from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  exact stemIn_head _ hl'

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_gen (j : Fin 4) : Gen originTagStems (.originProbeRace j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.probeRace j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_gen (j : Fin 4) : Gen originTagStems (.originRetCd j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.retCd j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

theorem bgate_grammar (j : Fin 4) : StemGrammar gateStems (Inv.family (.bgate j)) :=
  grammar_of_gen (bgate_gen j)

theorem bgateSide_grammar (s j : Fin 4) :
    StemGrammar gateSideStems (Inv.family (.bgateSide s j)) :=
  grammar_of_gen (bgateSide_gen s j)

theorem cdprime_grammar (j : Fin 4) : StemGrammar cdprimeStems (Inv.family (.cdprime j)) :=
  grammar_of_gen (cdprime_gen j)

theorem fup_grammar (s : Fin 4) : StemGrammar fupStems (Inv.family (.fup s)) :=
  grammar_of_gen (fup_gen s)

theorem originProbeRace_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originProbeRace j)) :=
  grammar_of_gen (originProbeRace_gen j)

theorem originRetCd_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originRetCd j)) :=
  grammar_of_gen (originRetCd_gen j)

end Tile.Construction.Family.OwnedFamGroupA



end

-- source: Tile.Construction.Family.OwnedFamGroupB
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

section Seed

open Tile.Construction.Family.Seed

end Seed

section Stitch

open Tile.Construction.Prefix.Stitch

theorem q6eStitch_grammar (j : Fin 4) :
    StemGrammar stitchStems (Inv.family (.q6eStitch j)) := by
  apply stemGrammar_of_gen
  intro i e l h
  obtain ⟨x, hx, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rw [hl]
  exact stemIn_frame (stitch_source_stem _ x hx) j

end Stitch

end Tile.Construction.Family.OwnedFamGroupB



end

-- source: Tile.Construction.Orientation.Heads
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Heads

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

theorem base_output (parity : Bool) :
    base parity xp = some (outputLabel parity) := by
  change ((Tile.Construction.Prefix.Decrement.reader parity false) xp).map labelSpell = _
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw] <;> rfl

theorem base_support (parity : Bool) (e : Direction 3)
    (h : base parity e ≠ none) : e = zm ∨ e = xp := by
  by_cases hi : e = zm
  · exact Or.inl hi
  by_cases ho : e = xp
  · exact Or.inr ho
  exfalso
  apply h
  change ((Tile.Construction.Prefix.Decrement.reader parity false) e).map labelSpell = none
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw]
  simp only [rawTile, if_neg hi, if_neg ho, Option.map_none]

theorem rotation_zm (turn : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        zm = zm := by
  generalize Tile.Construction.Native.QT.rhoPow turn.val = q
  cases q <;> rfl

theorem output_face (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn (output turn) =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) := by
  change (base parity ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).symm
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        xp))).map
      (Tile.Construction.Frames.Frozen.label turn) = _
  rw [Equiv.symm_apply_apply, base_output] <;> rfl

/-- The support statement keeps the actual rotated output, not a chosen alias. -/
theorem support (parity : Bool) (turn : Fin 4) (e : Direction 3)
    (h : ordinaryHead parity turn e ≠ none) : e = zm ∨ e = output turn := by
  have hbase : base parity
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          turn.val)).symm e) ≠ none :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none
        (Tile.Construction.Frames.Frozen.label turn) _).mp h
  rcases base_support parity _ hbase with hi | ho
  · exact Or.inl (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) hi
      simpa only [Equiv.apply_symm_apply, rotation_zm] using he)
  · exact Or.inr (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) ho
      simpa only [Equiv.apply_symm_apply, output] using he)

/-- Reindex every installed base generator before any physical projection. -/
theorem base_coverage (tile : PhysicalTile 3 String)
    (h : tile ∈ Tile.Construction.Family.FamiliesSmall.q6dFamily.stock) :
    ∃ parity : Bool, tile = base parity := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Decrement.installed_reindex i
  exact ⟨Tile.Construction.Prefix.Decrement.parity r, hr⟩

/-- Normalize only the designated Q6D catalog row, including frame zero. -/
theorem catalog_stock (turn : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d turn)).stock =
      (Tile.Construction.Frames.Frozen.family turn
          Tile.Construction.Family.FamiliesSmall.q6dFamily).stock := by
  by_cases hz : turn.val = 0
  · have ht : turn = 0 := Fin.ext hz
    subst turn
    change Tile.Construction.Family.FamiliesSmall.q6dFamily.stock =
      (Tile.Construction.Frames.Frozen.family 0
          Tile.Construction.Family.FamiliesSmall.q6dFamily).stock
    exact (Tile.Construction.Frames.Frozen.stock_family_zero
        Tile.Construction.Family.FamiliesSmall.q6dFamily).symm
  · change (if turn.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily else
      Tile.Construction.Frames.FrozenFamilies.frame .q6d turn).stock = _
    rw [if_neg hz] <;> rfl

/-- Every tile in the actual installed Q6D row retains its parity source. -/
theorem catalog_coverage (turn : Fin 4) (tile : PhysicalTile 3 String)
    (h : tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d turn)).stock) :
    ∃ parity : Bool, tile = ordinaryHead parity turn := by
  rw [catalog_stock, Tile.Construction.Frames.Frozen.stock_family] at h
  obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨parity, hp⟩ := base_coverage source hsource
  exact ⟨parity, congrArg (Tile.Construction.Frames.Frozen.tile turn) hp⟩

theorem not_delete6 (parity : Bool) (turn : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (ordinaryHead parity turn) := by
  intro hdelete
  obtain ⟨j, p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdelete
  have hcover : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (ordinaryHead parity turn) :=
    ⟨zm, output turn, support parity turn⟩
  rw [he] at hcover
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three j p) hcover

theorem seam_unchanged (parity : Bool) (turn : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll (ordinaryHead parity turn) =
        ordinaryHead parity turn :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _
      (not_delete6 parity turn)

/-- The actual P5 row keeps the original source witness for each generator. -/
theorem seam_generator_coverage (turn : Fin 4)
    (i : (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6d turn)).Index) :
    ∃ parity : Bool,
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6d turn)).gen i =
        ordinaryHead parity turn := by
  obtain ⟨parity, hp⟩ := catalog_coverage turn _
    (Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d turn)) i)
  exact ⟨parity, (congrArg Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll hp).trans
    (seam_unchanged parity turn)⟩

end Tile.Construction.Orientation.Heads



end

-- source: Tile.Construction.Head.EvenHeadInstalled
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadInstalled

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

theorem receiverBase_support (e : Direction 3) (h : receiverBase e ≠ none) :
    e = xm ∨ e = xp := by
  by_cases hi : e = xm
  · exact Or.inl hi
  by_cases ho : e = xp
  · exact Or.inr ho
  exfalso
  apply h
  simp [receiverBase, Tile.Construction.Head.EvenHeadStation.receiver,
    Tile.Construction.Prefix.EvenStation.spellTile, Tile.Construction.Prefix.EvenStation.reader,
    Tile.Construction.Prefix.EvenStation.evenSpell, readerTile, rawTile,
    Tile.Construction.Prefix.Transition.hasTail, hi, ho]

theorem headLabel_closed : Tile.Construction.Prefix.EvenSourceLabels.Closed (outputLabel false) :=
    (rfl)

theorem receiver_support (turn : Fin 4) (e : Direction 3)
    (h : receiver turn e ≠ none) : e = receiverPred turn ∨ e = output turn := by
  have hb : receiverBase ((Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn).symm e) ≠
      none :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none
        (Tile.Construction.Frames.Frozen.label turn) _).mp h
  rcases receiverBase_support _ hb with hi | ho
  · left
    have he := congrArg (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn) hi
    simpa only [Equiv.apply_symm_apply, receiverPred] using he
  · right
    have he := congrArg (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn) ho
    simpa only [Equiv.apply_symm_apply, output] using he

theorem receiverPred_eq_opposite (turn : Fin 4) :
    receiverPred turn = (output turn).opposite :=
  Tile.Construction.FrameZero.ProbeTailOwnFibre.turn_opp turn xp

theorem receiver_not_delete6 (turn : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 (receiver turn) := by
  intro hd
  obtain ⟨j,p,_,he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have hc : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover (receiver turn) :=
    ⟨receiverPred turn, output turn, receiver_support turn⟩
  rw [he] at hc
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three j p) hc

theorem receiver_seam_identity (turn : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll (receiver turn) = receiver turn :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _
      (receiver_not_delete6 turn)

/-- The generic frame theorem is instantiated with True, never with an
unproved P5 label-class membership assertion. -/
theorem q6e_installed_fibre (turn frame : Fin 4) :
    (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6e frame)).fibre
      (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) =
        if frame = turn then {receiver turn} else ∅ := by
  have hbase : Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre xm
      (some (outputLabel false)) = {receiverBase} :=
    Tile.Construction.Head.EvenHeadPrefixEven.sourceBase_fibre
  have h := Tile.Construction.FrameZero.ProbeTailOwnFibre.recv_frame
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e frame))
    frame (Tile.Construction.Probe.TailOwnPlatform.q6e_stock frame)
    (fun _ => True) (fun _ _ _ => True.intro)
    (Tile.Construction.FrameZero.ProbeTailOwnFibre.classShaped_q6e (fun _ => True))
        (fun _ => True.intro)
    turn (outputLabel false) headLabel_closed True.intro xm
  rw [hbase, Finset.image_singleton] at h
  change (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6e frame)).fibre
    (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) =
      (if frame = turn then {Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
                              (receiver turn)} else ∅) at h
  simpa only [receiver_seam_identity] using h

theorem q6e_receiver_frame (turn frame : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.q6e frame)).stock)
    (hf : tile (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) :
    frame = turn ∧ tile = receiver turn := by
  have hm : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
      (.q6e frame)).fibre
      (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, by simpa only [receiverPred_eq_opposite]
                                                            using hf⟩
  rw [q6e_installed_fibre] at hm
  by_cases hframe : frame = turn
  · rw [if_pos hframe] at hm
    exact ⟨hframe, Finset.mem_singleton.mp hm⟩
  · rw [if_neg hframe] at hm
    exact False.elim (Finset.notMem_empty _ hm)

/-- Actual U5 row membership and the real opposite HEAD face suffice. -/
theorem q6e_receiver_unique (turn frame : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.q6e frame)).stock)
    (hf : tile (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) : tile =
          receiver turn :=
  (q6e_receiver_frame turn frame tile ht hf).2

end Tile.Construction.Head.EvenHeadInstalled



end

-- source: Tile.Construction.Family.OwnedSpecial
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpecial

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp zm)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedPresent

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Model.ServiceInstallLayout (opp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

theorem suffix_inj (j j' : Fin 4) (h : Tile.Construction.Frames.Frozen.suffix j =
    Tile.Construction.Frames.Frozen.suffix j') :
    j = j' := by
  fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd h (by decide)

/-- The same base label in two frames: the frames agree. -/
theorem frame_eq_of_same {j j' : Fin 4} {a : String}
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' a) :
        j = j' :=
  suffix_inj j j' ((String.append_right_inj a).mp h)

end Tile.Construction.Family.OwnedSpecial



end

-- source: Tile.Construction.Head.EvenHeadFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadFrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory

theorem evenHead_eq :
    Tile.Construction.Prefix.Spelling.labelSpell (.north (.ln false .head 0)) = evenHead := rfl

theorem Head.not_target {l : String} (h : Head l) (tail : String) :
    l ≠ evenHead ++ tail := by
  obtain ⟨k, c, hk, hc, hne⟩ := h
  intro heq
  rw [heq, String.toList_append, List.getElem?_append_left hk] at hc
  exact hne hc.symm

theorem Head.append {l : String} (h : Head l) (tail : String) : Head (l ++ tail) := by
  obtain ⟨k, c, hk, hc, hne⟩ := h
  refine ⟨k, c, hk, ?_, hne⟩
  rw [String.toList_append,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

theorem head_of (l : String) (k : Nat) (hk : k < evenHead.toList.length)
    (hkn : l.toList[k]? ≠ none)
    (hkd : l.toList[k]? ≠ evenHead.toList[k]?) : Head l := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hkn
  exact ⟨k, c, hk, hc, fun heq => hkd (hc.trans heq)⟩

theorem head0 (l : String) (hkn : l.toList[0]? ≠ none)
    (hkd : l.toList[0]? ≠ some 'c') : Head l :=
  head_of l 0 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[0]? = some 'c' from rfl]; exact hkd)

theorem head7 (l : String) (hkn : l.toList[7]? ≠ none)
    (hkd : l.toList[7]? ≠ some 'n') : Head l :=
  head_of l 7 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[7]? = some 'n' from rfl]; exact hkd)

theorem head26 (l : String) (hkn : l.toList[26]? ≠ none)
    (hkd : l.toList[26]? ≠ some 'l') : Head l :=
  head_of l 26 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[26]? = some 'l' from rfl]; exact hkd)

theorem head27 (l : String) (hkn : l.toList[27]? ≠ none)
    (hkd : l.toList[27]? ≠ some 'n') : Head l :=
  head_of l 27 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[27]? = some 'n' from rfl]; exact hkd)

theorem head29 (l : String) (hkn : l.toList[29]? ≠ none)
    (hkd : l.toList[29]? ≠ some 'e') : Head l :=
  head_of l 29 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[29]? = some 'e' from rfl]; exact hkd)

theorem head34 (l : String) (hkn : l.toList[34]? ≠ none)
    (hkd : l.toList[34]? ≠ some 'Q') : Head l :=
  head_of l 34 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[34]? = some 'Q' from rfl]; exact hkd)

theorem faceHead_union {F G : Tile.Construction.Family.Family String} (hF : FaceHead F)
    (hG : FaceHead G) :
    FaceHead (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceHead_of_stock {F : Tile.Construction.Family.Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Head l) :
    FaceHead F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_head (l : Tile.Construction.Labels.LegSource.Label) :
    Head (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> simp only [Tile.Construction.Labels.LegSource.spell] <;> ((
                                                                                   first
                                                                                       | (apply head0 <;> (simp [String.toList_append]; done))
                                                                                       | (apply head7 <;> (simp [String.toList_append]; done))
                                                                                       | (apply head21 <;> (simp [String.toList_append]; done))
                                                                                       | (apply head26 <;> (simp [String.toList_append]; done))
                                                                                       | (apply head27 <;> (simp [String.toList_append]; done))
                                                                                       | (apply head29 <;> (simp [String.toList_append]; done))
                                                                                       | (apply head34 <;> (simp [String.toList_append]; done))))

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_head : Head Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  ((
      first
          | (apply head0 <;> (simp [String.toList_append]; done))
          | (apply head7 <;> (simp [String.toList_append]; done))
          | (apply head21 <;> (simp [String.toList_append]; done))
          | (apply head26 <;> (simp [String.toList_append]; done))
          | (apply head27 <;> (simp [String.toList_append]; done))
          | (apply head29 <;> (simp [String.toList_append]; done))
          | (apply head34 <;> (simp [String.toList_append]; done))))

/-- **Seed block.** Every face of the Z10B seed block has a separating head. -/
theorem seed_head : FaceHead Tile.Construction.FrameZero.Seed.family := by
  apply faceHead_of_stock
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Head l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_head m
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
    unfold Tile.Construction.FrameZero.Seed.predecessorTile
        Tile.Construction.Family.FamiliesSmall.mk at hl
    split_ifs at hl <;> simp only [Option.some.injEq, reduceCtorEq] at hl
    subst l
    exact leg_head .predecessor
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    unfold Tile.Construction.FrameZero.Seed.rootTile Tile.Construction.Family.FamiliesSmall.mk at hl
    split_ifs at hl <;> simp only [Option.some.injEq, reduceCtorEq] at hl
    subst l
    exact root_head

section Drop

open Tile.Construction.Prefix.DropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` (separated at position 7) or
`DRP7:…` (separated at position 0). -/
theorem prefix_head (g : String) : Head (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ((
        first
            | (apply head0 <;> (simp [String.toList_append]; done))
            | (apply head7 <;> (simp [String.toList_append]; done))
            | (apply head21 <;> (simp [String.toList_append]; done))
            | (apply head26 <;> (simp [String.toList_append]; done))
            | (apply head27 <;> (simp [String.toList_append]; done))
            | (apply head29 <;> (simp [String.toList_append]; done))
            | (apply head34 <;> (simp [String.toList_append]; done))))
  · ((
        first
            | (apply head0 <;> (simp [String.toList_append]; done))
            | (apply head7 <;> (simp [String.toList_append]; done))
            | (apply head21 <;> (simp [String.toList_append]; done))
            | (apply head26 <;> (simp [String.toList_append]; done))
            | (apply head27 <;> (simp [String.toList_append]; done))
            | (apply head29 <;> (simp [String.toList_append]; done))
            | (apply head34 <;> (simp [String.toList_append]; done))))

theorem bridge_head (g : String) (k : Nat) : Head (bridgeLabel g k) := by
  simp only [bridgeLabel]
  ((
      first
          | (apply head0 <;> (simp [String.toList_append]; done))
          | (apply head7 <;> (simp [String.toList_append]; done))
          | (apply head21 <;> (simp [String.toList_append]; done))
          | (apply head26 <;> (simp [String.toList_append]; done))
          | (apply head27 <;> (simp [String.toList_append]; done))
          | (apply head29 <;> (simp [String.toList_append]; done))
          | (apply head34 <;> (simp [String.toList_append]; done))))

theorem oldLaunch_head : Head (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ((
      first
          | (apply head0 <;> (simp [String.toList_append]; done))
          | (apply head7 <;> (simp [String.toList_append]; done))
          | (apply head21 <;> (simp [String.toList_append]; done))
          | (apply head26 <;> (simp [String.toList_append]; done))
          | (apply head27 <;> (simp [String.toList_append]; done))
          | (apply head29 <;> (simp [String.toList_append]; done))
          | (apply head34 <;> (simp [String.toList_append]; done))))

theorem portLabel_head : Head Tile.Construction.Labels.DRPString.portLabel := by
  simp only [Tile.Construction.Labels.DRPString.portLabel]
  ((
      first
          | (apply head0 <;> (simp [String.toList_append]; done))
          | (apply head7 <;> (simp [String.toList_append]; done))
          | (apply head21 <;> (simp [String.toList_append]; done))
          | (apply head26 <;> (simp [String.toList_append]; done))
          | (apply head27 <;> (simp [String.toList_append]; done))
          | (apply head29 <;> (simp [String.toList_append]; done))
          | (apply head34 <;> (simp [String.toList_append]; done))))

theorem private_prefix_head (g : String) : Head ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ((
      first
          | (apply head0 <;> (simp [String.toList_append]; done))
          | (apply head7 <;> (simp [String.toList_append]; done))
          | (apply head21 <;> (simp [String.toList_append]; done))
          | (apply head26 <;> (simp [String.toList_append]; done))
          | (apply head27 <;> (simp [String.toList_append]; done))
          | (apply head29 <;> (simp [String.toList_append]; done))
          | (apply head34 <;> (simp [String.toList_append]; done))))

/-- **Old DROP7 writer.** Read off the source fibre lemma: a face label
without a separating head would avoid every writer spelling, so its fibre
would be empty. -/
theorem old_head : FaceHead Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_head g))
    (fun g k hg => hn (hg ▸ bridge_head g k))
    (fun hg => hn (hg ▸ oldLaunch_head))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_head : FaceHead Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_head))
    (fun g hg => hn (hg ▸ private_prefix_head g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_head : FaceHead Tile.Construction.FrameZero.Drop.family :=
  faceHead_union old_head private_head

end Drop

/-- Fixed namespace-literal check; this does not enumerate source tiles. -/
theorem odd_literal_head (p : String) (hp : p ∈
    Tile.Construction.Family.OwnedFrameZero.oddHeads) : Head p := by
  simp only [Tile.Construction.Family.OwnedFrameZero.oddHeads, List.mem_cons, List.not_mem_nil,
      or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact head27 _ (by simp) (by simp)
  · exact head29 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)

/-- Fixed namespace-literal check; this does not enumerate source tiles. -/
theorem probe_literal_head (p : String) (hp : p ∈
    Tile.Construction.FrameZero.ProbeTailOwnClass.HProbe) : Head p := by
  simp only [Tile.Construction.FrameZero.ProbeTailOwnClass.HProbe, List.mem_cons, List.not_mem_nil,
      or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact head27 _ (by simp) (by simp)
  · exact head29 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head27 _ (by simp) (by simp)
  · exact head34 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)

/-- Fixed namespace-literal check; this does not enumerate source tiles. -/
theorem probe_reset_literal_head (p : String)
    (hp : p ∈ Tile.Construction.FrameZero.ProbeTailOwnClass.HReset) : Head p := by
  simp only [Tile.Construction.FrameZero.ProbeTailOwnClass.HReset, List.mem_cons, List.not_mem_nil,
      or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)

theorem p5_literal_head (p : String) (hp : p ∈
    Tile.Construction.FrameZero.ProbeTailOwnClass.HP5) :
    Head p := by
  rcases List.mem_append.mp hp with hp | hp
  · exact probe_literal_head p hp
  · exact probe_reset_literal_head p hp

theorem of_headIn {H : List String} {l : String}
    (heads : ∀ p ∈ H, Head p) (h : Tile.Construction.Family.OwnedCore.HeadIn H l) : Head l := by
  obtain ⟨p, hp, tail, htail⟩ := h
  obtain ⟨k, c, hk, hc, hne⟩ := heads p hp
  refine ⟨k, c, hk, ?_, hne⟩
  rw [← htail, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
  exact hc

/-- Every actual odd station face has an odd-Q6SER namespace witness. -/
theorem odd_head : FaceHead Tile.Construction.Prefix.OddFamily.stringFamily := by
  apply faceHead_of_stock
  intro t ht e l hl
  obtain ⟨s, b, q, a, ha, rfl⟩ :=
    (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff t).mp ht
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact of_headIn odd_literal_head (Tile.Construction.Family.OwnedPresent.oddPresents s b q a ha e m
      hm)

/-- Both PROBE parities are separated by their PROBE6 state-name namespace. -/
theorem probe_label_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Prefix.ProbeReader.labelSpell l) :=
  of_headIn p5_literal_head (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)

theorem reset_namespace_head (l : String) :
    Head (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ((
      first
          | (apply head0 <;> (simp [String.toList_append]; done))
          | (apply head7 <;> (simp [String.toList_append]; done))
          | (apply head21 <;> (simp [String.toList_append]; done))
          | (apply head26 <;> (simp [String.toList_append]; done))
          | (apply head27 <;> (simp [String.toList_append]; done))
          | (apply head29 <;> (simp [String.toList_append]; done))
          | (apply head34 <;> (simp [String.toList_append]; done))))

theorem reset_first_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> ((
                                                                      first
                                                                          | (apply head0 <;> (simp [String.toList_append]; done))
                                                                          | (apply head7 <;> (simp [String.toList_append]; done))
                                                                          | (apply head21 <;> (simp [String.toList_append]; done))
                                                                          | (apply head26 <;> (simp [String.toList_append]; done))
                                                                          | (apply head27 <;> (simp [String.toList_append]; done))
                                                                          | (apply head29 <;> (simp [String.toList_append]; done))
                                                                          | (apply head34 <;> (simp [String.toList_append]; done))))

theorem reset_final_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> ((
                                                                      first
                                                                          | (apply head0 <;> (simp [String.toList_append]; done))
                                                                          | (apply head7 <;> (simp [String.toList_append]; done))
                                                                          | (apply head21 <;> (simp [String.toList_append]; done))
                                                                          | (apply head26 <;> (simp [String.toList_append]; done))
                                                                          | (apply head27 <;> (simp [String.toList_append]; done))
                                                                          | (apply head29 <;> (simp [String.toList_append]; done))
                                                                          | (apply head34 <;> (simp [String.toList_append]; done))))

theorem reset_edge_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Head (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ((
      first
          | (apply head0 <;> (simp [String.toList_append]; done))
          | (apply head7 <;> (simp [String.toList_append]; done))
          | (apply head21 <;> (simp [String.toList_append]; done))
          | (apply head26 <;> (simp [String.toList_append]; done))
          | (apply head27 <;> (simp [String.toList_append]; done))
          | (apply head29 <;> (simp [String.toList_append]; done))
          | (apply head34 <;> (simp [String.toList_append]; done))))

/-- Every working-reset role face has a separating head. -/
theorem reset_role_head (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Head l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_final_head _
      | with_reducible exact reset_edge_head _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_namespace_head _

theorem return_port_head (a : Tile.Construction.Prefix.Return.Port) :
    Head (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;> ((
                                                               first
                                                                   | (apply head0 <;> (simp [String.toList_append]; done))
                                                                   | (apply head7 <;> (simp [String.toList_append]; done))
                                                                   | (apply head21 <;> (simp [String.toList_append]; done))
                                                                   | (apply head26 <;> (simp [String.toList_append]; done))
                                                                   | (apply head27 <;> (simp [String.toList_append]; done))
                                                                   | (apply head29 <;> (simp [String.toList_append]; done))
                                                                   | (apply head34 <;> (simp [String.toList_append]; done))))

theorem seal_port_head (a : Tile.Construction.Prefix.SealLN.Port) :
    Head (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo false .head 3))
  | _ => dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; ((
                                                                 first
                                                                     | (apply head0 <;> (simp [String.toList_append]; done))
                                                                     | (apply head7 <;> (simp [String.toList_append]; done))
                                                                     | (apply head21 <;> (simp [String.toList_append]; done))
                                                                     | (apply head26 <;> (simp [String.toList_append]; done))
                                                                     | (apply head27 <;> (simp [String.toList_append]; done))
                                                                     | (apply head29 <;> (simp [String.toList_append]; done))
                                                                     | (apply head34 <;> (simp [String.toList_append]; done))))

/-- **Core.** Every face of each of the six core components has a separating
head; the PROBE repair only appends `#side0` on `yp`. -/
theorem core_head : FaceHead Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · exact odd_head i e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_head r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_head m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_head m
  · exact of_headIn p5_literal_head
      (Tile.Construction.FrameZero.ProbeTailOwnClass.station_headIn _
        (Tile.Construction.Family.Family.gen_mem_stock
            Tile.Construction.FrameZero.Probe.stationFamily i) e l h)
  · exact of_headIn p5_literal_head
      (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_headIn _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Probe.resetFamily
            i) e l h)

/-- The installed frame decoder keeps source provenance and appends its frame tag. -/
theorem installed_head (j : Fin 4) :
    FaceHead (r5Inventory.family (.z10b j)) := by
  intro i e l h
  obtain ⟨a, ha, rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e l
      h
  have hz : Head a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact seed_head k _ a hk
    · exact drop_head k _ a hk
    · exact core_head k _ a hk
  exact hz.append (Tile.Construction.Frames.Frozen.suffix j)

/-- The installed Z10B family, on every face, excludes the even HEAD output
in every independent query frame. -/
theorem installed_face_ne (sourceFrame queryFrame : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ (r5Inventory.family (.z10b sourceFrame)).stock)
    (e : Direction 3) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label queryFrame
      (Tile.Construction.Prefix.Spelling.labelSpell (.north (.ln false .head 0)))) := by
  intro h
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hs := installed_head sourceFrame i e _ h
  exact hs.not_target (Tile.Construction.Frames.Frozen.suffix queryFrame)
    (congrArg (fun a => a ++ Tile.Construction.Frames.Frozen.suffix queryFrame) evenHead_eq)

end Tile.Construction.Head.EvenHeadFrameZero



end

-- source: Tile.Construction.Head.EvenForeign
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

/-- A fixed character witness separates two finite namespace prefixes.
The arbitrary appended tails never enter the comparison. -/
theorem mismatch_separates {p : String} {n : Nat} {c d : Char}
    (hp : p.toList[n]? = some c) (hh : headLabel.toList[n]? = some d)
    (hne : c ≠ d) : Sep p [headLabel] := by
  intro h hm
  have heq : h = headLabel := List.mem_singleton.mp hm
  subst h
  constructor
  · rintro ⟨tail, ht⟩
    have hc := Tile.Construction.Passes.Delay.DepositCatalogForeign.entry_append p.toList tail n c
        hp
    have hc' : headLabel.toList[n]? = some c := by simpa only [ht] using hc
    exact hne (Option.some.inj (hc'.symm.trans hh))
  · rintro ⟨tail, ht⟩
    have hd := Tile.Construction.Passes.Delay.DepositCatalogForeign.entry_append headLabel.toList
        tail n d hh
    have hd' : p.toList[n]? = some d := by simpa only [ht] using hd
    exact hne (Option.some.inj (hp.symm.trans hd'))

/-- Normalize the target once, before inspecting any source literal. -/
theorem headLabel_literal :
    headLabel = "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]" := rfl

theorem head_char0 : headLabel.toList[0]? = some 'c' := by
  rw [headLabel_literal] <;> rfl

theorem head_char4 : headLabel.toList[4]? = some 'r' := by
  rw [headLabel_literal] <;> rfl

theorem head_char7 : headLabel.toList[7]? = some 'n' := by
  rw [headLabel_literal] <;> rfl

theorem head_char27 : headLabel.toList[27]? = some 'n' := by
  rw [headLabel_literal] <;> rfl

/-- Keep the target character explicit. Source-character inequality, rather
than a metavariable character produced by `rfl`, drives literal separation. -/
theorem literal_mismatch {p : String} (n : Nat) (d : Char)
    (hh : headLabel.toList[n]? = some d)
    (hp : p.toList[n]? ≠ none) (hne : p.toList[n]? ≠ some d) :
    Sep p [headLabel] := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hp
  apply mismatch_separates hc hh
  intro he
  exact hne (hc.trans (congrArg some he))

theorem gate_sep : ∀ p ∈ gateStems, Sep p [headLabel] := by
  intro p hp
  simp only [gateStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> ((
                                   first
                                       | (apply literal_mismatch 0 'c' head_char0 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 4 'r' head_char4 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 7 'n' head_char7 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 27 'n' head_char27 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem gateSide_sep : ∀ p ∈ gateSideStems, Sep p [headLabel] := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · ((
        first
            | (apply literal_mismatch 0 'c' head_char0 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
            | (apply literal_mismatch 4 'r' head_char4 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
            | (apply literal_mismatch 7 'n' head_char7 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
            | (apply literal_mismatch 27 'n' head_char27 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))
  · exact gate_sep p hp

theorem cbp_sep : ∀ p ∈ cbpStems, Sep p [headLabel] := by
  intro p hp
  simp only [cbpStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> ((
                                                     first
                                                         | (apply literal_mismatch 0 'c' head_char0 <;>
                                                             (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                                         | (apply literal_mismatch 4 'r' head_char4 <;>
                                                             (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                                         | (apply literal_mismatch 7 'n' head_char7 <;>
                                                             (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                                         | (apply literal_mismatch 27 'n' head_char27 <;>
                                                             (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem cdprime_sep : ∀ p ∈ cdprimeStems, Sep p [headLabel] := by
  intro p hp
  have heq : p = "c43-r1-RET:" := List.mem_singleton.mp hp
  subst p
  ((
      first
          | (apply literal_mismatch 0 'c' head_char0 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 4 'r' head_char4 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 7 'n' head_char7 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 27 'n' head_char27 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem fan_sep : ∀ p ∈ fanStems, Sep p [headLabel] := by
  intro p hp
  simp only [fanStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> ((
                                   first
                                       | (apply literal_mismatch 0 'c' head_char0 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 4 'r' head_char4 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 7 'n' head_char7 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 27 'n' head_char27 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem fup_sep : ∀ p ∈ fupStems, Sep p [headLabel] := by
  intro p hp
  have heq : p = "c43-r1-F" := List.mem_singleton.mp hp
  subst p
  ((
      first
          | (apply literal_mismatch 0 'c' head_char0 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 4 'r' head_char4 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 7 'n' head_char7 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 27 'n' head_char27 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem leg_sep : ∀ p ∈ legStems, Sep p [headLabel] := by
  intro p hp
  have heq : p = "c43-word-" := List.mem_singleton.mp hp
  subst p
  ((
      first
          | (apply literal_mismatch 0 'c' head_char0 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 4 'r' head_char4 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 7 'n' head_char7 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 27 'n' head_char27 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem originGate_sep : ∀ p ∈ originGateStems, Sep p [headLabel] := by
  intro p hp
  simp only [originGateStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> ((
                                   first
                                       | (apply literal_mismatch 0 'c' head_char0 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 4 'r' head_char4 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 7 'n' head_char7 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 27 'n' head_char27 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem originTag_sep : ∀ p ∈ originTagStems, Sep p [headLabel] := by
  intro p hp
  have heq : p = "WRITER_ORIGIN_E:" := List.mem_singleton.mp hp
  subst p
  ((
      first
          | (apply literal_mismatch 0 'c' head_char0 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 4 'r' head_char4 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 7 'n' head_char7 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
          | (apply literal_mismatch 27 'n' head_char27 <;>
              (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem originSeal_sep : ∀ p ∈ originSealStems, Sep p [headLabel] := by
  intro p hp
  simp only [originSealStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> ((
                                   first
                                       | (apply literal_mismatch 0 'c' head_char0 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 4 'r' head_char4 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 7 'n' head_char7 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 27 'n' head_char27 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem stitch_sep : ∀ p ∈ stitchStems, Sep p [headLabel] := by
  intro p hp
  simp only [stitchStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> ((
                                                     first
                                                         | (apply literal_mismatch 0 'c' head_char0 <;>
                                                             (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                                         | (apply literal_mismatch 4 'r' head_char4 <;>
                                                             (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                                         | (apply literal_mismatch 7 'n' head_char7 <;>
                                                             (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                                         | (apply literal_mismatch 27 'n' head_char27 <;>
                                                             (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem stripped_sep : ∀ p ∈ strippedStems, Sep p [headLabel] := by
  intro p hp
  simp only [strippedStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> ((
                                               first
                                                   | (apply literal_mismatch 0 'c' head_char0 <;>
                                                       (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                                   | (apply literal_mismatch 4 'r' head_char4 <;>
                                                       (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                                   | (apply literal_mismatch 7 'n' head_char7 <;>
                                                       (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                                   | (apply literal_mismatch 27 'n' head_char27 <;>
                                                       (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem ret_sep : ∀ p ∈ retStems, Sep p [headLabel] := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · ((
        first
            | (apply literal_mismatch 0 'c' head_char0 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
            | (apply literal_mismatch 4 'r' head_char4 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
            | (apply literal_mismatch 7 'n' head_char7 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
            | (apply literal_mismatch 27 'n' head_char27 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))
  · rcases List.mem_cons.mp hp with rfl | hp
    · ((
          first
              | (apply literal_mismatch 0 'c' head_char0 <;>
                  (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
              | (apply literal_mismatch 4 'r' head_char4 <;>
                  (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
              | (apply literal_mismatch 7 'n' head_char7 <;>
                  (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
              | (apply literal_mismatch 27 'n' head_char27 <;>
                  (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))
    · exact stripped_sep p hp

theorem seed_sep : ∀ p ∈ seedStems, Sep p [headLabel] := by
  intro p hp
  simp only [seedStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> ((
                                         first
                                             | (apply literal_mismatch 0 'c' head_char0 <;>
                                                 (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                             | (apply literal_mismatch 4 'r' head_char4 <;>
                                                 (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                             | (apply literal_mismatch 7 'n' head_char7 <;>
                                                 (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                             | (apply literal_mismatch 27 'n' head_char27 <;>
                                                 (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem race_sep : ∀ p ∈ race55Stems, Sep p [headLabel] := by
  intro p hp
  simp only [race55Stems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    ((
        first
            | (apply literal_mismatch 0 'c' head_char0 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
            | (apply literal_mismatch 4 'r' head_char4 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
            | (apply literal_mismatch 7 'n' head_char7 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
            | (apply literal_mismatch 27 'n' head_char27 <;>
                (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem drp_sep : ∀ p ∈ Tile.Construction.Family.ProbeTailOwnForeign.drpStems,
    Sep p [headLabel] := by
  intro p hp
  simp only [Tile.Construction.Family.ProbeTailOwnForeign.drpStems, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl <;> ((
                                   first
                                       | (apply literal_mismatch 0 'c' head_char0 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 4 'r' head_char4 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 7 'n' head_char7 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 27 'n' head_char27 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem seam_sep : ∀ p ∈ seamStems, Sep p [headLabel] := by
  intro p hp
  simp only [seamStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> ((
                                   first
                                       | (apply literal_mismatch 0 'c' head_char0 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 4 'r' head_char4 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 7 'n' head_char7 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 27 'n' head_char27 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

/-- The semantic-constructor census retains arbitrary frame and side fields.
This is a proved exclusion for seventeen source families, not a stock table. -/
theorem foreign_free (f : Tile.Construction.Labels.Inventory.Fam) (hf : ForeignFamily f) :
    Free (HeadIn [headLabel]) (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        f) := by
  cases f with
  | bgate j => exact free_installed_of_grammar (bgate_grammar j) gate_sep seam_sep
  | bgateSide s j =>
    exact free_installed_of_grammar (bgateSide_grammar s j) gateSide_sep seam_sep
  | cbp s => exact free_installed_of_grammar (cbp_grammar s) cbp_sep seam_sep
  | cdprime j => exact free_installed_of_grammar (cdprime_grammar j) cdprime_sep seam_sep
  | drp j =>
    exact free_installed_of_grammar (Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j)
        drp_sep seam_sep
  | f j => exact False.elim hf
  | fan s => exact free_installed_of_grammar (fan_grammar s) fan_sep seam_sep
  | fup s => exact free_installed_of_grammar (fup_grammar s) fup_sep seam_sep
  | leg j => exact free_installed_of_grammar (leg_grammar j) leg_sep seam_sep
  | originGate j =>
    exact free_installed_of_grammar (originGate_grammar j) originGate_sep seam_sep
  | originProbeRace j =>
    exact free_installed_of_grammar (originProbeRace_grammar j) originTag_sep seam_sep
  | originRetCd j =>
    exact free_installed_of_grammar (originRetCd_grammar j) originTag_sep seam_sep
  | originSeal j =>
    exact free_installed_of_grammar (originSeal_grammar j) originSeal_sep seam_sep
  | q6d j => exact False.elim hf
  | q6eStitch j =>
    exact free_installed_of_grammar (q6eStitch_grammar j) stitch_sep seam_sep
  | q6e j => exact False.elim hf
  | race55 j => exact free_installed_of_grammar (race55_grammar j) race_sep seam_sep
  | ret j => exact free_installed_of_grammar (ret_grammar j) ret_sep seam_sep
  | retSide s j =>
    exact free_installed_of_grammar (retSide_grammar s j) stripped_sep seam_sep
  | seed => exact free_installed_of_grammar seed_grammar seed_sep seam_sep
  | z10b j => exact False.elim hf

theorem head_in (turn : Fin 4) :
    HeadIn [headLabel] (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  have h : HeadIn [headLabel] headLabel :=
    ⟨headLabel, List.mem_singleton_self _, ⟨[], List.append_nil _⟩⟩
  exact h.append _

theorem foreign_no_receiver (f : Tile.Construction.Labels.Inventory.Fam) (hf : ForeignFamily f)
    (turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f).stock)
        (e : Direction 3) :
    tile e ≠ some (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  intro he
  exact foreign_free f hf tile ht e _ he (head_in turn)

/-- The existing seam repair adds only its reset-start namespace. This
helper transports a closed actual old-family exclusion without evaluating
its stock or assuming the repair is pointwise the identity. -/
theorem installed_no_receiver (f : Tile.Construction.Labels.Inventory.Fam) (turn : Fin 4)
    (hold : ∀ (tile : PhysicalTile 3 String),
      tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock → ∀ e,
        tile e ≠ some (Tile.Construction.Frames.Frozen.label turn headLabel))
    (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f).stock)
        (e : Direction 3) :
    tile e ≠ some (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  have hfree : Free (fun l => l = Tile.Construction.Frames.Frozen.label turn headLabel)
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f) := by
    apply free_installed_of_old
    · intro old hstock face label hface heq
      subst label
      exact hold old hstock face hface
    · intro frame parity _ heq
      have hn := not_headIn_of_stemIn seam_sep (seam_grammar (frame + 2) parity)
      rw [heq] at hn
      exact hn (head_in turn)
  intro hface
  exact hfree tile ht e _ hface rfl

/-- Q6D's even landing is an emitter on xp, not a second LN receiver.
The opposite-face test and suffix injectivity also exclude cross-frame keys. -/
theorem q6d_no_receiver (turn frame : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.q6d frame)).stock) :
    tile (output turn).opposite ≠ some (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨parity, hp⟩ := seam_generator_coverage frame i
  rw [hp]
  intro hface
  have hn : ordinaryHead parity frame (output turn).opposite ≠ none := by
    rw [hface]
    exact Option.some_ne_none _
  rcases support parity frame (output turn).opposite hn with hi | ho
  · have hrot : (output turn).opposite = turnJ turn xm :=
      (turnJ_opp turn xp).symm
    have hb : turnJ turn xm = turnJ turn zm :=
      hrot.symm.trans (hi.trans (rotation_zm turn).symm)
    have bad : (xm : Direction 3) = zm := (turnJ turn).injective hb
    cases bad
  · rw [ho, output_face] at hface
    have hl := Option.some.inj hface
    cases parity with
    | false =>
      have he : frame = turn := Tile.Construction.Family.OwnedSpecial.frame_eq_of_same hl
      subst frame
      have hb : turnJ turn xm = turnJ turn xp := (turnJ_opp turn xp).trans ho
      have bad : (xm : Direction 3) = xp := (turnJ turn).injective hb
      cases bad
    | true =>
      have hc := congrArg (fun s : String => s.toList[29]?) hl
      have hodd : (Tile.Construction.Frames.Frozen.label frame (outputLabel true)).toList[29]? =
          some 'o' :=
        Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append (outputLabel true)
            (Tile.Construction.Frames.Frozen.suffix frame)
          29 'o' (by rfl)
      have heven : (Tile.Construction.Frames.Frozen.label turn headLabel).toList[29]? = some 'e' :=
        Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append headLabel
            (Tile.Construction.Frames.Frozen.suffix turn)
          29 'e' (by rfl)
      rw [hodd, heven] at hc
      have hn := congrArg Char.toNat (Option.some.inj hc)
      cases hn

end Tile.Construction.Head.EvenForeign



end

-- source: Tile.Construction.Head.ContactEven
section

set_option autoImplicit false

namespace Tile.Construction.Head.ContactEven

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Head.EvenHeadInstalled

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Complete installed Z10B exclusion follows all seed, DROP and core source
summands before the seam transfer. No odd-parity restriction is postulated. -/
theorem Z10B_no_receiver (frame turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.z10b frame)).stock)
    (e : Direction 3) :
    tile e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel false)) :=
  Tile.Construction.Head.EvenForeign.installed_no_receiver (.z10b frame) turn
    (fun old hold face => Tile.Construction.Head.EvenHeadFrameZero.installed_face_ne
      frame turn old hold face) tile ht e

/-- Semantic source-family decomposition of the entire actual U5 stock.
Only the direct-even Q6E source owns the opposite fibre. -/
theorem U5_receiver_unique_proof (turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : tile (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) :
    tile = receiver turn := by
  obtain ⟨family, hfamily⟩ := Tile.Construction.Family.Inventory.mem_stock.mp ht
  by_cases hforeign : Tile.Construction.Head.EvenForeign.ForeignFamily family
  · exact False.elim (Tile.Construction.Head.EvenForeign.foreign_no_receiver
      family hforeign turn tile hfamily (output turn).opposite hf)
  · cases family <;> try exact False.elim (hforeign trivial)
    case f frame =>
      exact False.elim (F_no_receiver frame turn tile hfamily (output turn).opposite hf)
    case q6d frame =>
      exact False.elim (Tile.Construction.Head.EvenForeign.q6d_no_receiver turn frame tile hfamily
          hf)
    case q6e frame =>
      exact q6e_receiver_unique turn frame tile hfamily hf
    case z10b frame =>
      exact False.elim (Z10B_no_receiver frame turn tile hfamily (output turn).opposite hf)

end Tile.Construction.Head.ContactEven



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Head in
open Tile.Construction.Head.ContactEven in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in
open Tile.Construction.Orientation.Heads in
open Tile.Construction.Head.EvenHeadInstalled in
theorem solution :
    ∀ (turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : tile (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))),
    tile = receiver turn :=
  @Tile.Construction.Head.ContactEven.U5_receiver_unique_proof
end
