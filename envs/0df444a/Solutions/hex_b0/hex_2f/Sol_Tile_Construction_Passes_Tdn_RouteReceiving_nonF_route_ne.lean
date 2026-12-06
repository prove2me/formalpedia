-- Prove2me | solution 1 for Tile.Construction.Passes.Tdn.RouteReceiving.nonF_route_ne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:49:59.213598+00:00
-- url     : https://prove2.me/submissions/853b41a3-2622-4979-96a4-95a03337c5f1

import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Theorems.hex_65.hex_7c.Thm_Tile_Construction_Prefix_EvenSourceLabels_resetSpell_shaped
import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp
import Theorems.hex_1b.hex_6c.Thm_Tile_Construction_Family_OwnedFamGroupB_stitch_source_stem
import Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
import Theorems.hex_a4.hex_01.Thm_Tile_Construction_Family_ProbeTailOwnForeign_q6d_grammar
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
import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
import Theorems.hex_b9.hex_7a.Thm_Tile_Construction_Prefix_EvenSourceLabels_base_closed
import Theorems.hex_73.hex_07.Thm_Tile_Construction_Passes_Tdm_RouteRegistration_regular_route_free
import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
import Theorems.hex_8f.hex_67.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_CatalogueComplement_z10b_shear_ne
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Theorems.hex_5f.hex_44.Thm_Tile_Construction_Prefix_EvenSourceLabels_family_stem
import Theorems.hex_b3.hex_9c.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_CatalogueComplement_z10b_reset_ne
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
import Lean
import Mathlib.Data.List.Infix
import Mathlib.Computability.Primrec.List
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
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
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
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
import Init.SizeOf
import Init.System.IO
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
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
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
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
import Init.Ext
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Set.CoeSort
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.PiLex
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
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
import Init.Tactics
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
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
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
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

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

-- source: Tile.Construction.FrameZero.Core
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Core

open Tile.Checker.FiniteSingletonTrace

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Tile.Construction.Prefix.OddFamily.stringFamily.stock ∪
      (Tile.Construction.Prefix.WorkingReset.family.stock ∪
        (Tile.Construction.Prefix.Return.family.stock ∪
          (Tile.Construction.Prefix.SealLN.family.stock ∪
            (Tile.Construction.FrameZero.Probe.stationFamily.stock ∪
              Tile.Construction.FrameZero.Probe.resetFamily.stock)))) := by
  simp only [coreFamily, Tile.Construction.Family.Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      t ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨
      t ∈ Tile.Construction.Prefix.Return.family.stock ∨
      t ∈ Tile.Construction.Prefix.SealLN.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Core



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

-- source: Tile.Construction.Prefix.PrefixeTypedFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

/-- The four typed components of the source union. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock ↔
      t ∈ Tile.Construction.Prefix.EvenStation.family.stock ∨
      t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Prefix.PrefixeTypedFamily



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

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

/-- **The PROBE stations with the side-zero fork repair**: shaped, possibly tagged. -/
theorem probeStation_shape (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : BaseShape ℓ := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
        (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d =
      some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨ℓ0, h', rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact Or.inl (probeSpell_shaped l)
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact Or.inr ⟨_, probeSpell_shaped l, rfl⟩

/-- **The retained PROBE reset roles are shaped.** -/
theorem reset_shaped (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Shaped ℓ := by
  obtain ⟨r, -, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact resetSpell_shaped p

/-- A generated face of frame `j` is the frame label of a face of a source-union tile. -/
theorem family_face (j : Fin 4) (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).Index)
    (e : Direction 3) (l : String) (h : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen
        i e = some l) :
    ∃ t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock, ∃ d : Direction 3, ∃ ℓ : String,
      t d = some ℓ ∧ l = Tile.Construction.Frames.Frozen.label j ℓ := by
  change Tile.Construction.Frames.Frozen.tile j
      (Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase i, _, ℓ, hℓ, rfl⟩

end Tile.Construction.Prefix.EvenSourceLabels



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

-- source: Tile.Construction.Passes.Lift.PaintLiftRaw
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves setFace)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN)

open Tile.Construction.Passes.Out.BtermLiftJ (P dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR spellWR baseR spellR txR TR LoR WR HR routeR tailPieceR tailForkTileR lowerPieceR westPieceR westTileR middleForkTileR headPieceR TB LoB WB HB Low)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- **The five raw blocks are clean** (no shear or missing label), kernel-checked. -/
theorem clean_blocks :
    TBr.all (fun m => cleanTile m.2) = true ∧ (LoBr true).all (fun m => cleanTile m.2) = true ∧
    (LoBr false).all (fun m => cleanTile m.2) = true ∧ WR.all (fun m => cleanTile m.2) = true ∧
    headPieceR.all (fun m => cleanTile m.2) = true := by
  decide

/-- **The launch label occurs only on the head's last tile, on `+z`**, kernel-checked. -/
theorem launch_blocks :
    TBr.all (fun m => noLaunch m.2) = true ∧ (LoBr true).all (fun m => noLaunch m.2) = true ∧
    (LoBr false).all (fun m => noLaunch m.2) = true ∧ WR.all (fun m => noLaunch m.2) = true ∧
    headPieceR.dropLast.all (fun m => noLaunch m.2) = true ∧
    headPieceR.getLast?.all (fun m => launchZp m.2) = true := by
  decide

theorem headPieceR_ne : headPieceR ≠ [] := by
  intro h
  have : headPieceR.length = 0 := by rw [h]; rfl
  exact absurd this (by decide)

theorem last_launchZp : launchZp (headPieceR.getLast headPieceR_ne).2 = true := by
  have h := launch_blocks.2.2.2.2.2
  rw [List.getLast?_eq_some_getLast headPieceR_ne, Option.all_some] at h
  exact h

end

end Tile.Construction.Passes.Lift.PaintLiftRaw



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

theorem nodup_all : (allE.map inLabR).Nodup := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem inFaceR (en : EntR) (h : (en.t en.ind).isSome = true) :
    en.t en.ind = some (inLabR en) := by
  unfold inLabR
  cases ht : en.t en.ind with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l => rfl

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

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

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

theorem shallow_of_notShear {l : LR} (hl : NotShear l) : Shallow l := by
  cases l <;> first | exact absurd hl id | trivial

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

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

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

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

theorem suffix_facts (j : Fin 4) (hj : j.val ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) ∧
    (Tile.Construction.Frames.Frozen.suffix j).toList.reverse[1]? = some 'F' ∧
    2 ≤ (Tile.Construction.Frames.Frozen.suffix j).toList.length := by
  fin_cases j
  · exact absurd rfl hj
  all_goals exact ⟨by decide, by decide, by decide⟩

theorem lastChar_ne (j : Fin 4) (hj : j.val ≠ 0) :
    Tile.Construction.Travel.TrvStationOrient.lastChar j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem label_last_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.getLast?_append, (suffix_facts j hj).1]
  rfl

theorem label_second_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.reverse[1]? = some 'F' := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; have := (suffix_facts j hj).2.2; omega)]
  exact (suffix_facts j hj).2.1

theorem not_fs_label (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    ¬ FrameSafe (Tile.Construction.Frames.Frozen.label j a) := by
  rintro (h | h)
  · unfold EndsBr at h
    rw [label_last_ne0 j hj a] at h
    exact lastChar_ne j hj (Option.some.inj h)
  · exact h (label_second_ne0 j hj a)

theorem label_zero_eq (j : Fin 4) (hj : j.val = 0) (a : String) :
    Tile.Construction.Frames.Frozen.label j a = a := by
  have : j = 0 := Fin.ext hj
  subst this
  exact Tile.Construction.Frames.Frozen.label_zero a

/-- A framed label whose base is frame-safe determines its frame and its base. -/
theorem frame_eq {a c : String} {j j' : Fin 4} (ha : FrameSafe a) (hc : FrameSafe c)
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' c) :
        j = j' ∧ a = c := by
  have hjj : j = j' := by
    by_cases hj : j.val = 0 <;> by_cases hj' : j'.val = 0
    · exact Fin.ext (hj.trans hj'.symm)
    · rw [label_zero_eq j hj] at h
      exact absurd (h ▸ ha) (not_fs_label j' hj' c)
    · rw [label_zero_eq j' hj'] at h
      exact absurd (h ▸ hc) (not_fs_label j hj a)
    · have h1 := label_last_ne0 j hj a
      rw [h, label_last_ne0 j' hj' c] at h1
      have h2 := Option.some.inj h1
      revert h2 hj hj'
      fin_cases j <;> fin_cases j' <;> decide
  subst hjj
  exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Prefix.EvenTdnReset
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenTdnReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Two prefix-incomparable strings cannot be prefixes of one common string. -/
theorem ne_of_starts {A B L R : String}
    (hAB : ¬ A.toList <+: B.toList) (hBA : ¬ B.toList <+: A.toList)
    (hL : Starts A L) (hR : Starts B R) (heq : L = R) : False := by
  have hA : A.toList <+: R.toList := heq ▸ hL
  rcases List.prefix_or_prefix_of_prefix hA hR with h | h
  · exact hAB h
  · exact hBA h

/-- A spelling whose exposed leading literal is prefix-incomparable with the TDN reset
start differs from that label. -/
theorem reset_ne_of_starts {A L : String} {j : Tile.Construction.Passes.Tdn.Core.Pass}
    {q : Bool}
    (hAB : ¬ A.toList <+: ("c43-r1-reset-start[" : String).toList)
    (hBA : ¬ ("c43-r1-reset-start[" : String).toList <+: A.toList)
    (hL : Starts A L) :
    L ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  intro heq
  exact ne_of_starts (A := A) (B := "c43-r1-reset-start[") hAB hBA hL
    (by dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart]; unfold Starts; simp
            [String.append_assoc]) heq

theorem keyName_root (j : Tile.Construction.Passes.Tdn.Core.Pass) :
    (∃ r : String, Tile.Construction.Passes.Tdn.Core.keyName j = "T" ++ r) ∨
      Tile.Construction.Passes.Tdn.Core.keyName j = "Q6SER-land" := by
  unfold Tile.Construction.Passes.Tdn.Core.keyName
  split
  · exact Or.inl ⟨"DN" ++ toString (j.val + 1), by
      rw [← String.append_assoc, show ("T" ++ "DN" : String) = "TDN" by decide]⟩
  · exact Or.inr rfl

/-- A Q6E/`Q6SER` dormant reset label differs from every TDN reset start. -/
theorem dormant_label_ne (par : Bool) (name : String)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell par ++
      ",dormant-" ++ name ++ "]") ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases q
  · -- q false
    rcases keyName_root j with ⟨r, hr⟩ | hr
    · -- T key
          cases par
          · -- par false
            intro heq
            have hL : Starts ("c43-r1-reset-start[e,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell false ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[e,T") (Tile.Construction.Passes.Tdn.Core.resetStart j
                false) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[e,dormant-")
                (B := "c43-r1-reset-start[e,T")
              (by decide) (by decide) hL hR heq
          · -- par true

            intro heq
            have hL : Starts ("c43-r1-reset-start[o,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell true ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[e,T") (Tile.Construction.Passes.Tdn.Core.resetStart j
                false) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[o,dormant-")
                (B := "c43-r1-reset-start[e,T")
              (by decide) (by decide) hL hR heq
    · -- Q6SER-land key
          cases par
          · -- par false
            intro heq
            have hL : Starts ("c43-r1-reset-start[e,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell false ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[e,Q6SER-l")
                (Tile.Construction.Passes.Tdn.Core.resetStart j false) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[e,dormant-")
                (B := "c43-r1-reset-start[e,Q6SER-l")
              (by decide) (by decide) hL hR heq
          · -- par true

            intro heq
            have hL : Starts ("c43-r1-reset-start[o,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell true ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[e,Q6SER-l")
                (Tile.Construction.Passes.Tdn.Core.resetStart j false) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[o,dormant-")
                (B := "c43-r1-reset-start[e,Q6SER-l")
              (by decide) (by decide) hL hR heq
  · -- q true
    rcases keyName_root j with ⟨r, hr⟩ | hr
    · -- T key
          cases par
          · -- par false
            intro heq
            have hL : Starts ("c43-r1-reset-start[e,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell false ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[o,T") (Tile.Construction.Passes.Tdn.Core.resetStart j
                true) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[e,dormant-")
                (B := "c43-r1-reset-start[o,T")
              (by decide) (by decide) hL hR heq
          · -- par true

            intro heq
            have hL : Starts ("c43-r1-reset-start[o,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell true ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[o,T") (Tile.Construction.Passes.Tdn.Core.resetStart j
                true) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[o,dormant-")
                (B := "c43-r1-reset-start[o,T")
              (by decide) (by decide) hL hR heq
    · -- Q6SER-land key
          cases par
          · -- par false
            intro heq
            have hL : Starts ("c43-r1-reset-start[e,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell false ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[o,Q6SER-l")
                (Tile.Construction.Passes.Tdn.Core.resetStart j true) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[e,dormant-")
                (B := "c43-r1-reset-start[o,Q6SER-l")
              (by decide) (by decide) hL hR heq
          · -- par true

            intro heq
            have hL : Starts ("c43-r1-reset-start[o,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell true ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[o,Q6SER-l")
                (Tile.Construction.Passes.Tdn.Core.resetStart j true) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[o,dormant-")
                (B := "c43-r1-reset-start[o,Q6SER-l")
              (by decide) (by decide) hL hR heq

/-- The reset-start spelling's comma/dormant literal grouping is only associativity. -/
theorem dormant_combine (p : Bool) (s : String) :
    ((("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell p) ++ ",") ++
      ("dormant-" ++ s)) ++ "]" =
    ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++
      ",dormant-" ++ s ++ "]") := by
  apply String.toList_injective
  simp only [String.toList_append, String.toList_ofList, List.append_assoc]
  rfl

/-- Every typed Q6SER station spelling differs from every TDN reset start. -/
theorem labelSpell_reset_ne (l : Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Prefix.Spelling.labelSpell l ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases l with
  | north g =>
    cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.northPortSpell,
      Tile.Construction.Prefix.Spelling.northBase]
    all_goals
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-north[north17[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
  | downDown g =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "z9-down[z9-down[")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | entryRoute =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER[entry-route]")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | guide p s port =>
    cases port
    · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-guide-in[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
    · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-edge[guide,")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
    · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-guide-fork[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
  | doubleIn p s b =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER-double-in[")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | doubleOut p s b =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER-double-out[")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | doubleEdge p s b i =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-edge[Q6SER,double-store,")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | markIn p s =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SEAL-mark[")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | markEdge p s i =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-edge[Q6SEAL,mark,")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | backwriteIn =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER[backwrite,o,in]")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | backwriteEdge i =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-edge[Q6SER,backwrite,o,")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | backwriteResume =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER[backwrite,o,resume]")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | resetStart p key =>
    cases key with
    | complete =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.resetKeySpell]
      fin_cases j <;> cases p <;> cases q <;> decide
    | dormant s =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.resetKeySpell]
      rw [dormant_combine p (Tile.Construction.Prefix.State.sourceName s)]
      exact dormant_label_ne p (Tile.Construction.Prefix.State.sourceName s) j q

/-- The even station spelling differs from the TDN reset start: the two BACKWRITE literals
are added to the Q6SER grammar. -/
theorem evenSpell_reset_ne (l : Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Prefix.EvenStation.evenSpell l ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases l with
  | backwriteIn =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
      Tile.Construction.Prefix.EvenStation.backwriteIn]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER[backwrite,e,in]")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | backwriteResume =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
      Tile.Construction.Prefix.EvenStation.backwriteResume]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER[backwrite,e,resume]")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | _ =>
    simpa only [Tile.Construction.Prefix.EvenStation.evenSpell] using
      labelSpell_reset_ne _ j q

/-- The repaired even BACKWRITE edge labels differ from every TDN reset start. -/
theorem backwriteEdge_reset_ne (i : Nat) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (q : Bool) :
    Tile.Construction.Prefix.EvenStation.backwriteEdge i ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  dsimp only [Tile.Construction.Prefix.EvenStation.backwriteEdge]
  intro heq
  exact reset_ne_of_starts (A := "c43-r1-edge[Q6SER,backwrite,e,")
    (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq

/-- Every face label of an even station piece differs from every TDN reset start. -/
theorem stationPiece_reset_ne (s : Tile.Construction.Prefix.State.State)
    (b : Bool) (q0 : Position 3) (t : PhysicalTile 3 String)
    (hm : (q0, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q1, t1⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evenSpell_reset_ne l j q
  · obtain ⟨i, -, he⟩ := List.mem_map.mp
      (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hm)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases
      (fun ℓ => ℓ ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q)
      (evenSpell_reset_ne .backwriteIn j q)
      (evenSpell_reset_ne .backwriteResume j q)
      (fun k => backwriteEdge_reset_ne k j q) i e ℓ h
  · obtain ⟨⟨q1, t1⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evenSpell_reset_ne l j q

/-- Every face label of the typed even station family differs from every TDN reset start. -/
theorem station_reset_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_reset_ne i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h j q

/-- Every typed PROBE spelling differs from every TDN reset start. -/
theorem probeSpell_reset_ne (l : Tile.Construction.Prefix.ProbeReader.Label)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Prefix.ProbeReader.labelSpell l ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases l with
  | north g =>
    cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
      Tile.Construction.Prefix.ProbeReader.northPortSpell,
      Tile.Construction.Prefix.ProbeReader.northBase]
    all_goals
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-north[north17[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
  | guide p s port =>
    cases port
    · dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-guide-in[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
    · dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-edge[guide,")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
    · dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-guide-fork[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
  | resetStart p key =>
    cases key with
    | continueKey =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.resetKeySpell]
      fin_cases j <;> cases p <;> cases q <;> decide
    | terminalKey =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.resetKeySpell]
      fin_cases j <;> cases p <;> cases q <;> decide
    | dormant s =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.resetKeySpell]
      have hpar : Tile.Construction.Prefix.ProbeReader.paritySpell p =
          Tile.Construction.Prefix.Spelling.paritySpell p := rfl
      rw [hpar, dormant_combine p (Tile.Construction.Prefix.ProbeState.sourceName s)]
      exact dormant_label_ne p (Tile.Construction.Prefix.ProbeState.sourceName s) j q

/-- A `#side0`-tagged label is never a TDN reset start (the endings differ). -/
theorem side0_ne_reset (a : String) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (q : Bool) :
    a ++ "#side0" ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  intro h
  have hlast := congrArg (fun s => s.toList.getLast?) h
  have hL : (a ++ "#side0").toList.getLast? = some '0' := by
    rw [String.toList_append, List.getLast?_append]
    rfl
  have hR : (Tile.Construction.Passes.Tdn.Core.resetStart j q).toList.getLast? = some ']' := by
    fin_cases j <;> cases q <;> decide
  rw [hL, hR] at hlast
  exact absurd (Option.some.inj hlast) (by decide)

/-- Every PROBE reset port differs from every TDN reset start. -/
theorem resetPort_reset_ne (p : Tile.Construction.Prefix.ProbeResetLN.Port)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell p ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases p with
  | edge p ph i =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeResetLN.phaseStem]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-edge[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | continueIn p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    fin_cases j <;> cases p <;> cases q <;> decide
  | terminalIn p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    fin_cases j <;> cases p <;> cases q <;> decide
  | tailFork p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-reset-tail-fork[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | lower p first =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-reset-lower[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | westIn p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-reset-west-in[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | arrive p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-reset-arrive[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | upper p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-reset-upper[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | launch p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    exact probeSpell_reset_ne _ j q
  | r2 =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-r2-port[]")
      (by decide) (by decide) (by unfold Starts; simp) heq

/-- Every retained even seal port differs from every TDN reset start. -/
theorem sealSpell_reset_ne (p : Tile.Construction.Prefix.SealLN.Port)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases p with
  | edge ph i =>
    show ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString i ++ "]]") ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SEAL-even[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | forkIn =>
    show ("c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]") ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SEAL-even[")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | continuePort =>
    show ("c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]") ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SEAL-even[")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | stopPort =>
    show ("c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]") ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SEAL-even[")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | originalReset =>
    show "c43-r1-reset-start[e,Q6SER-complete]" ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q
    fin_cases j <;> cases q <;> decide
  | directReturn =>
    show "c43-r1-Q6SER-direct-return-even[to-q0]" ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER-direct-return-even[")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | launch =>
    show Tile.Construction.Prefix.ProbeReader.labelSpell
      (.north (.lo true .head 3)) ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q
    exact probeSpell_reset_ne _ j q

/-- Every retained even seal face label differs from every TDN reset start. -/
theorem seal_reset_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock)
    (d : Direction 3) (ℓ : String) (h : t d = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d).map
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell = some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact sealSpell_reset_ne p j q

/-- Every repaired PROBE station face label differs from every TDN reset start. -/
theorem probeStation_reset_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock)
    (d : Direction 3) (ℓ : String) (h : t d = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
      (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d = some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨ℓ0, h', rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact probeSpell_reset_ne l j q
  · exact side0_ne_reset ℓ0 j q

/-- Every retained PROBE reset role differs from every TDN reset start. -/
theorem probeReset_reset_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock)
    (d : Direction 3) (ℓ : String) (h : t d = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  obtain ⟨r, -, rfl⟩ :=
    (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
    Tile.Construction.Prefix.ProbeResetLN.spell = some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact resetPort_reset_ne p j q

/-- No face label of the typed Q6E source union is a TDN reset start. -/
theorem sourceBase_reset_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock)
    (d : Direction 3) (ℓ : String) (h : t d = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock t).mp ht with
    ht | ht | ht | ht
  · exact station_reset_ne t ht d ℓ h j q
  · exact seal_reset_ne t ht d ℓ h j q
  · exact probeStation_reset_ne t ht d ℓ h j q
  · exact probeReset_reset_ne t ht d ℓ h j q

/-- A TDN reset start ends in `]`. -/
theorem resetStart_endsBr (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Travel.TrvStationOrient.EndsBr
      (Tile.Construction.Passes.Tdn.Core.resetStart j q) := by
  unfold Tile.Construction.Travel.TrvStationOrient.EndsBr
  fin_cases j <;> cases q <;> decide

/-- A `#side0`-tagged label is frame-safe: its second-to-last character is not `F`. -/
theorem side0_frameSafe (a : String) :
    Tile.Construction.Travel.TrvComponentOrient.FrameSafe (a ++ "#side0") := by
  right
  rw [String.toList_append, List.reverse_append]
  simp

/-- A Q6E source face label is frame-safe. -/
theorem sourceLabel_frameSafe (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock)
    (d : Direction 3) (ℓ : String) (h : t d = some ℓ) :
    Tile.Construction.Travel.TrvComponentOrient.FrameSafe ℓ := by
  rcases Tile.Construction.Prefix.EvenSourceLabels.base_closed t ht d ℓ h with hc | ⟨a, rfl⟩
  · exact Or.inl hc
  · exact side0_frameSafe a

/-- No TDN reset start is a face label of the original Q6E source, at any frame. -/
theorem q6e_tdn_reset_ne (jf f : Fin 4) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).Index) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).gen i
        (Tile.Construction.Travel.TrvStationOrient.rot f
          Tile.Checker.TreeStock.ym) ≠
      some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.resetStart j p)) := by
  intro hface
  obtain ⟨t, ht, d, ℓ, hℓ, heq⟩ :=
    Tile.Construction.Prefix.EvenSourceLabels.family_face jf i _ _ hface
  have hsrc : Tile.Construction.Travel.TrvComponentOrient.FrameSafe
      (Tile.Construction.Passes.Tdn.Core.resetStart j p) := Or.inl (resetStart_endsBr j p)
  have hℓfs : Tile.Construction.Travel.TrvComponentOrient.FrameSafe ℓ :=
    sourceLabel_frameSafe t ht d ℓ hℓ
  obtain ⟨-, hbase⟩ :=
    Tile.Construction.Travel.TrvComponentOrient.frame_eq hsrc hℓfs heq
  exact sourceBase_reset_ne t ht d ℓ hℓ j p hbase.symm

end Tile.Construction.Prefix.EvenTdnReset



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

theorem HeadIn.of_stemIn {H : List String} {ℓ : String} (h : StemIn H ℓ) : HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Delay.StemClash
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StemClash

open Tile.Construction.Family.OwnedCore

/-- A clash survives any extension of both sides. -/
theorem clash_ext :
    ∀ {a b a' b' : List Char}, Clash a b = true → a <+: a' → b <+: b' → ¬ a' <+: b'
  | [], _, _, _, h, _, _ => by simp [Clash] at h
  | _ :: _, [], _, _, h, _, _ => by simp [Clash] at h
  | x :: xs, y :: ys, a', b', h, ⟨ra, ha⟩, ⟨rb, hb⟩ => by
    subst ha; subst hb
    rintro ⟨r, hr⟩
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hr
    obtain ⟨hxy, hr⟩ := hr
    simp only [Clash, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact h hxy
    · exact clash_ext h (List.prefix_append xs ra) (List.prefix_append ys rb)
        ⟨r, by rw [List.append_assoc]; exact hr⟩

theorem clash_comm : ∀ a b : List Char, Clash a b = Clash b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [Clash, clash_comm xs ys]
    cases h : (x == y) <;> simp_all [bne, BEq.comm]

/-- Separation of a stem list from a head list, from the clash of their character lists. -/
theorem sep_all_of_lists {P H : List String} {PL HL : List (List Char)}
    (hP : P.map String.toList = PL) (hH : H.map String.toList = HL)
    (h : PL.all (fun a => HL.all (fun b => Clash a b)) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp q hq
  have ha : p.toList ∈ PL := hP ▸ List.mem_map_of_mem hp
  have hb : q.toList ∈ HL := hH ▸ List.mem_map_of_mem hq
  have hc : Clash p.toList q.toList = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

end Tile.Construction.Passes.Delay.StemClash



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

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

/-- A frozen frame only appends its suffix. -/
theorem stemIn_frame {P : List String} {ℓ : String} (h : StemIn P ℓ) (j : Fin 4) :
    StemIn P (Tile.Construction.Frames.Frozen.label j ℓ) :=
  h.append _

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

theorem noLaunch_of_shallow (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (hne : l ≠ .launch) (hbad : ∀ n, l ≠ .shear .launch n) : NoLaunch l := by
  cases l
  case launch => exact (hne rfl).elim
  case shear a n =>
    change NoLaunch a
    change Tile.Construction.Passes.Lift.SpellFaithful.NotShear a at hl
    cases a
    case launch => exact (hbad n rfl).elim
    case shear a m => exact hl.elim
    case missing => exact hl.elim
    all_goals trivial
  all_goals trivial

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)

open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp clean_blocks launch_blocks TBr LoBr)

open Tile.Construction.Passes.Out.BtermLiftJ (mem_dirs)

theorem allGood_cons {m : MoveR} {xs : List MoveR} :
    AllGood (m :: xs) ↔ TileGood m.2 ∧ AllGood xs := by simp [AllGood]

theorem allGood_append {xs ys : List MoveR} :
    AllGood (xs ++ ys) ↔ AllGood xs ∧ AllGood ys := by
  simp only [AllGood, List.mem_append]
  exact ⟨fun h => ⟨fun m hm => h m (.inl hm), fun m hm => h m (.inr hm)⟩,
    fun h m hm => hm.elim (h.1 m) (h.2 m)⟩

theorem rawGood_cons {m : MoveR} {xs : List MoveR} :
    RawGood (m :: xs) ↔ (YNoLaunch m.2 ∧ TileGood m.2) ∧ RawGood xs := by
  simp [RawGood]

theorem getD_ne_launch (o : Option LR) (ho : o ≠ some .launch) :
    o.getD .missing ≠ .launch := by
  cases o with
  | none => intro h; cases h
  | some l => intro h; exact ho (congrArg some h)

theorem crossed_ne_launch (m : MoveR) (hm : YNoLaunch m.2) (up : Bool) :
    crossedGlueR m up ≠ .launch := by
  cases up
  · exact getD_ne_launch _ hm.2
  · exact getD_ne_launch _ hm.1

theorem setFace_good (t : PhysicalTile 3 LR) (d : Direction 3) (g : Option LR)
    (ht : TileGood t) (hg : ∀ l, g = some l → GoodLabel l) :
    TileGood (setFaceR t d g) := by
  intro e l h
  simp only [setFaceR] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

theorem clean_tile_good (t : PhysicalTile 3 LR) (ht : cleanTile t = true) :
    TileGood t := by
  intro e l he
  have h := List.all_eq_true.mp ht e (mem_dirs e)
  simp only [he, Option.all_some] at h
  cases l with
  | shear l k => simp [cleanL] at h
  | _ => trivial

theorem noLaunch_y (t : PhysicalTile 3 LR) (ht : noLaunch t = true) :
    YNoLaunch t := by
  exact ⟨of_decide_eq_true (List.all_eq_true.mp ht yp (mem_dirs yp)),
    of_decide_eq_true (List.all_eq_true.mp ht ym (mem_dirs ym))⟩

theorem launchZp_y (t : PhysicalTile 3 LR) (ht : launchZp t = true) :
    YNoLaunch t := by
  have hp := of_decide_eq_true (List.all_eq_true.mp ht yp (mem_dirs yp))
  have hm := of_decide_eq_true (List.all_eq_true.mp ht ym (mem_dirs ym))
  exact ⟨fun h => (by decide : yp ≠ zp) (hp.mp h),
    fun h => (by decide : ym ≠ zp) (hm.mp h)⟩

theorem raw_of_clean_noLaunch (xs : List MoveR)
    (hc : xs.all (fun m => cleanTile m.2) = true)
    (hn : xs.all (fun m => noLaunch m.2) = true) : RawGood xs := by
  intro m hm
  exact ⟨noLaunch_y _ (List.all_eq_true.mp hn m hm),
    clean_tile_good _ (List.all_eq_true.mp hc m hm)⟩

theorem rawT_good : RawGood TBr :=
  raw_of_clean_noLaunch _ clean_blocks.1 launch_blocks.1

theorem rawLo_good (first : Bool) : RawGood (LoBr first) := by
  cases first
  · exact raw_of_clean_noLaunch _ clean_blocks.2.2.1 launch_blocks.2.2.1
  · exact raw_of_clean_noLaunch _ clean_blocks.2.1 launch_blocks.2.1

theorem rawW_good : RawGood WR :=
  raw_of_clean_noLaunch _ clean_blocks.2.2.2.1 launch_blocks.2.2.2.1

theorem rawH_good : RawGood headPieceR := by
  intro m hm
  refine ⟨?_, clean_tile_good _ (List.all_eq_true.mp clean_blocks.2.2.2.2 m hm)⟩
  have hs : headPieceR.dropLast ++
      [headPieceR.getLast Tile.Construction.Passes.Lift.PaintLiftRaw.headPieceR_ne] =
          headPieceR := by
    simp only [List.dropLast_append_getLast]
  rw [← hs] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact noLaunch_y _ (List.all_eq_true.mp launch_blocks.2.2.2.2.1 m hm)
  · have he := List.mem_singleton.mp hm
    rw [he]
    exact launchZp_y _ Tile.Construction.Passes.Lift.PaintLiftRaw.last_launchZp

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling

attribute [local irreducible] Old

end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

end Tile.Construction.Passes.Lift.LftCopyGrammar



end

-- source: Tile.Construction.Passes.Tdn.RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR inFaceR faces_all nodup_all spellT roleTileL)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem inLabR_inj {en en' : EntR} (hen : en ∈ allE) (hen' : en' ∈ allE)
    (h : inLabR en = inLabR en') : en = en' :=
  List.inj_on_of_nodup_map nodup_all hen hen' h

end Tile.Construction.Passes.Tdn.RouteOrient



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

-- source: Tile.Construction.Passes.Tdn.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL Shp CanonN NSN)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Passes.Tdn.StationOrient (RecvN)

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR inLab_shallow)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem keyed_fs (j : Pass) (base : String) :
    FrameSafe (Tile.Construction.Passes.Tdn.Route.keyed j base) := by
  unfold Tile.Construction.Passes.Tdn.Route.keyed
  apply fs_append
  · fin_cases j <;> decide
  · fin_cases j <;> decide

theorem route_fs (j : Pass) (p : Bool) (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    FrameSafe (spellT j p l) := by
  cases l with
  | resetStart =>
    left
    dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.resetStart]
    apply endsBr_append; exact endsBr_br
  | launch =>
    left
    change EndsBr (Tile.Construction.Passes.Tdn.Core.nextLaunch j p)
    unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
    split
    · dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase]
      apply endsBr_append; exact endsBr_brbr
    · dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
        Tile.Construction.Passes.Tdn.Core.northBase]
      apply endsBr_append; exact endsBr_brbr
  | shear l' k =>
    left
    dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.shearSpelling]
    apply endsBr_append; exact endsBr_br
  | missing => exact (hl : False).elim
  | _ => exact keyed_fs j _

end Tile.Construction.Passes.Tdn.ComponentOrient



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

-- source: Tile.Construction.Prefix.WorkingResetContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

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

end Tile.Construction.Prefix.WorkingResetContact



end

-- source: Tile.Construction.Prefix.PeriodicReturnContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.PeriodicReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.WorkingReset (returnExit)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Every working-reset face label is a private namespace label, the reset entry or the
direct-return head seam. -/
theorem wr_label_cases (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String)
    (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) :
    (∃ m, l = Tile.Construction.Prefix.WorkingReset.namespaceReset m) ∨
      l = Tile.Construction.Prefix.WorkingReset.resetEntry ∨ l =
          Tile.Construction.Prefix.WorkingReset.returnEntry := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    rcases Tile.Construction.Prefix.WorkingResetContact.resetTile_some a i e l h with
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · split
      · cases a
        · exact Or.inr (Or.inl rfl)
        all_goals exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases a
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inr rfl)
  | inr b =>
    rcases Tile.Construction.Prefix.WorkingResetContact.resetFork_some b e l h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases b <;> exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

end Tile.Construction.Prefix.PeriodicReturnContact



end

-- source: Tile.Construction.Prefix.EvenStationForeign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems drp_grammar)

open Tile.Construction.Prefix.EvenStationHeads

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    StemIn SDe (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> ((
                                                                                    ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                                       String.reduceAppend])
                                                                                     repeat (first
                                                                                       | with_reducible apply StemIn.append
                                                                                       | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
                                                                                     done)))

theorem root_stem : StemIn SDe Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

/-- **Seed block**: every face label has a separated stem. -/
theorem seed_stem : ∀ τ ∈ Tile.Construction.FrameZero.Seed.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SDe l := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      StemIn SDe l := by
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

theorem prefix_stem (g : String) : StemIn SDe (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ((
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
         done)))
  · ((
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
         done)))

theorem bridge_stem (g : String) (k : Nat) : StemIn SDe (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem oldLaunch_stem : StemIn SDe (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem portLabel_stem : StemIn SDe Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem private_prefix_stem (g : String) : StemIn SDe ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem old_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SDe l := by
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
    (l : String), τ e = some l → StemIn SDe l := by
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
    τ e = some l → StemIn SDe l := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_stem τ h e l hl
  · exact private_stem τ h e l hl

end Drop

theorem wr_stem (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : StemIn coreE l := by
  rcases Tile.Construction.Prefix.PeriodicReturnContact.wr_label_cases r e l h with
      ⟨m, rfl⟩ | rfl | rfl
  · dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
    ((
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
         done)))
  · dsimp only [Tile.Construction.Prefix.WorkingReset.resetEntry]
    ((
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
         done)))
  · dsimp only [Tile.Construction.Prefix.WorkingReset.returnEntry]
    ((
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
         done)))

theorem return_stem (p : Tile.Construction.Prefix.Return.Port) :
    StemIn coreE (Tile.Construction.Prefix.Return.spell p) := by
  cases p <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;> ((
                                                               ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                  String.reduceAppend])
                                                                repeat (first
                                                                  | with_reducible apply StemIn.append
                                                                  | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
                                                                done)))

end Tile.Construction.Prefix.EvenStationForeign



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

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

namespace ActualInput

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT beforeBridgeT afterBridgeT shearGoT shearMovesT)

open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain (GoodLabel TileGood YNoLaunch AllGood RawGood allGood_cons allGood_append rawGood_cons setFace_good)

/-- The negative shear changes bridge directions, not its label invariant. -/
theorem bridge_good (g : LR) (up : Bool) (k : Fin 7) (hg : g ≠ .launch) :
    TileGood (bridgeTileT g up k) := by
  intro e l h
  simp only [bridgeTileT] at h
  split_ifs at h <;> cases h <;> exact hg

theorem bridges_good (a b : MoveR) (g : LR) (up : Bool) (hg : g ≠ .launch) :
    AllGood (bridgeMovesT a b g up) := by
  intro m hm
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  exact bridge_good g up k hg

theorem before_good (a : MoveR) (g : LR) (up : Bool)
    (ha : TileGood a.2) (hg : g ≠ .launch) :
    TileGood (beforeBridgeT a g up).2 :=
  setFace_good _ _ _ ha (by rintro l ⟨⟩; exact hg)

theorem after_good (a : MoveR) (g : LR) (up : Bool)
    (ha : TileGood a.2) (hg : g ≠ .launch) :
    TileGood (afterBridgeT a g up).2 :=
  setFace_good _ _ _ (setFace_good _ _ _ ha (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hg)

theorem go_good (oldPrev shiftedPrev : MoveR) (xs : List MoveR)
    (hraw : YNoLaunch oldPrev.2) (hprev : TileGood shiftedPrev.2)
    (hxs : RawGood xs) : AllGood (shearGoT oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGoT,AllGood] using hprev
  | cons cur rest ih =>
    rw [rawGood_cons] at hxs
    have hnext : TileGood (shiftedT cur).2 := hxs.1.2
    have hup : crossedGlueT oldPrev true ≠ .launch :=
      Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.crossed_ne_launch oldPrev hraw true
    have hdown : crossedGlueT oldPrev false ≠ .launch :=
      Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.crossed_ne_launch oldPrev hraw false
    simp only [shearGoT]
    split
    · rw [allGood_append,allGood_cons]
      exact ⟨⟨before_good _ _ _ hprev hup,bridges_good _ _ _ _ hup⟩,
        ih _ _ hxs.1.1 (after_good _ _ _ hnext hup) hxs.2⟩
    · split
      · rw [allGood_append,allGood_cons]
        exact ⟨⟨before_good _ _ _ hprev hdown,bridges_good _ _ _ _ hdown⟩,
          ih _ _ hxs.1.1 (after_good _ _ _ hnext hdown) hxs.2⟩
      · rw [allGood_cons]
        exact ⟨hprev,ih _ _ hxs.1.1 hnext hxs.2⟩

theorem moves_good (xs : List MoveR) (hxs : RawGood xs) :
    AllGood (shearMovesT xs) := by
  cases xs with
  | nil => simp [shearMovesT,AllGood]
  | cons first rest =>
    rw [rawGood_cons] at hxs
    exact go_good _ _ _ hxs.1.1 hxs.1.2 hxs.2

theorem annotated_tile (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt) (xs : List MoveR)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈
        Tile.Construction.Passes.Tdn.RouteJ.annotateR pr xs) :
    ∃ m ∈ xs, en.t=m.2 := by
  induction xs generalizing pr with
  | nil => cases hen
  | cons m rest ih =>
    simp only [Tile.Construction.Passes.Tdn.RouteJ.annotateR,List.mem_cons] at hen
    rcases hen with rfl | hen
    · exact ⟨m,List.mem_cons_self,rfl⟩
    · obtain ⟨n,hn,equal⟩ := ih _ hen
      exact ⟨n,List.mem_cons_of_mem _ hn,equal⟩

/-- Original raw-block certificates and structural shear induction exclude
sheared launch on every emitted route tile face, without a new decision table. -/
theorem tile_good (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈ actualE) :
    TileGood en.t := by
  simp only [actualE,List.mem_append] at hen
  rcases hen with (((hen | hen) | hen) | hen) | hen
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawT_good m hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawLo_good true) m
        hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawLo_good false) m
        hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawW_good m hm).2
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawH_good m hm

end ActualInput

/-- Both recursive parser-domain restrictions come from the actual receiver,
including bridges; the reference stock's extra LU is not emitted. -/
theorem actual_receiving_domain (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ actualE) :
    Shallow (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) ∧
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) := by
  have all : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE :=
      List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen
  have shallow := Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en all
  refine ⟨shallow,Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.noLaunch_of_shallow _
      shallow ?_ ?_⟩
  · have labels := Tile.Construction.Passes.Tdn.RouteJ.nodup_all
    have decomposition : Tile.Construction.Passes.Tdn.RouteJ.allE=actualE ++
        [Tile.Construction.Passes.Tdn.RouteJ.luE] := rfl
    have lu : Tile.Construction.Passes.Tdn.RouteJ.inLabR
        Tile.Construction.Passes.Tdn.RouteJ.luE=LR.launch := rfl
    rw [decomposition,List.map_append,List.map_cons,List.map_nil,lu] at labels
    exact (List.nodup_append.mp labels).2.2 _ (List.mem_map_of_mem hen) _ (by simp)
  · intro n equal
    have good := ActualInput.tile_good en hen en.ind _
      (Tile.Construction.Passes.Tdn.RouteJ.inFaceR en (Tile.Construction.Passes.Tdn.RouteJ.faces_all
          en all).1)
    rw [equal] at good
    exact good rfl

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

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

theorem actual_not_launch (en : EntR) (hen : en ∈ actualE) : inLabR en≠LR.launch := by
  intro equal
  have domain := (actual_receiving_domain en hen).2
  rw [equal] at domain
  exact domain.elim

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

open Tile.Construction.Passes.Lift.Lift1J (Ent inLab)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

/-- Reset is exactly the first original route entry. -/
theorem reset_entry_eq (en : EntR) (hen : en ∈ actualE)
    (reset : inLabR en = .resetStart) :
    en = Tile.Construction.Passes.Tdn.RouteJ.headE Tile.Construction.Passes.Tdn.RouteJ.eT := by
  apply Tile.Construction.Passes.Tdn.RouteOrient.inLabR_inj (actual_all en hen)
    (Tile.Construction.Passes.Tdn.RouteJ.headE_mem Tile.Construction.Passes.Tdn.RouteJ.sub_allE.1)
  exact reset.trans
    (show inLabR (Tile.Construction.Passes.Tdn.RouteJ.headE
        Tile.Construction.Passes.Tdn.RouteJ.eT) = LR.resetStart from rfl).symm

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

open Tile.Construction.Family.ProbeTailOwnForeign (drp_grammar q6d_grammar)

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

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL spellT)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN spellN spellG)

open Tile.Construction.Passes.Tdn.RouteOrient (rTile)

/-- The recursive original support excludes shear-launch as well as launch. -/
theorem actual_receiving_domain (en : EntR) (hen : en ∈ actualE) :
    Tile.Construction.Passes.Lift.SpellFaithful.Shallow (inLabR en) ∧
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch (inLabR en) :=
  Tile.Construction.Passes.Tdm.RouteRegistration.actual_receiving_domain en hen

theorem actual_not_launch (en : EntR) (hen : en ∈ actualE) :
    inLabR en ≠ LR.launch :=
  Tile.Construction.Passes.Tdm.RouteRegistration.actual_not_launch en hen

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm xp)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab readerTileL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN spellG)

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

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear)

open Tile.Construction.Family.OwnedCore

/-- Only original ordinary constructors are inspected. All pass, parity,
index and source-key fields remain symbolic. -/
theorem route_ordinary_stem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) :
    StemIn Tile.Construction.Passes.Tdm.RouteRegistration.route_ordinary_heads
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l) := by
  cases l <;> (try exact ordinary.elim) <;>
    (try exact (notReset rfl).elim) <;> (try exact (notLaunch rfl).elim)
  all_goals
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    simp only [← String.append_assoc, String.reduceAppend]
    repeat (first
      | exact StemIn.lit (by decide)
      | apply StemIn.append)

theorem route_ordinary_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    HeadIn Tile.Construction.Passes.Tdm.RouteRegistration.route_ordinary_heads
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          l)) :=
  (HeadIn.of_stemIn
    (route_ordinary_stem j p l ordinary notReset notLaunch)).append _

/-- Reuse the accepted catalogue fold. Q6E and Z10B stay separate. -/
theorem regular_nonF_ordinary_ne (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ k, fam ≠ .f k)
    (notEven : ∀ k, fam ≠ .q6e k)
    (notZ : ∀ k, fam ≠ .z10b k)
    (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l)) := by
  intro face
  exact Tile.Construction.Passes.Tdm.RouteRegistration.regular_route_free fam nonF notEven notZ
    u hu e _ face (route_ordinary_head j p l ordinary notReset notLaunch f)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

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

open Tile.Construction.Family.ProbeTailOwnForeign (drp_grammar q6d_grammar)

theorem sep_chars_sound {P H : List String} {PC HC : List (List Char)}
    (hp : P.map String.toList = PC) (hh : H.map String.toList = HC)
    (sep : SepChars PC HC) : ∀ p ∈ P, Sep p H := by
  intro p hpm h hhm
  apply sep p.toList _ h.toList _
  · rw [← hp]; exact List.mem_map_of_mem hpm
  · rw [← hh]; exact List.mem_map_of_mem hhm

theorem reset_head (j : Pass) (p : Bool) (f : Fin 4) :
    HeadIn extraHeads (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.resetStart j p)) := by
  apply HeadIn.append
  apply HeadIn.of_stemIn
  unfold Tile.Construction.Passes.Tdn.Core.resetStart Tile.Construction.Passes.Tdn.Core.keyName
  split <;> cases p <;>
    simp only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]
  all_goals repeat (first | exact StemIn.lit (by decide) | apply StemIn.append)

theorem shear_head (j : Pass) (p : Bool) (l : LR) (k : Nat) (f : Fin 4) :
    HeadIn extraHeads (Tile.Construction.Frames.Frozen.label f (spellT j p (.shear l k))) := by
  apply HeadIn.append
  apply HeadIn.of_stemIn
  dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.shearSpelling]
  repeat (first | exact StemIn.lit (by decide) | apply StemIn.append)

theorem regular_extra_free (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ k, fam ≠ .f k) (notEven : ∀ k, fam ≠ .q6e k)
    (notZ : ∀ k, fam ≠ .z10b k) :
    Free (HeadIn extraHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family fam) := by
  cases fam with
  | f j => exact (nonF j rfl).elim
  | q6e j => exact (notEven j rfl).elim
  | z10b j => exact (notZ j rfl).elim
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) (by decide)
  | bgateSide side j => exact free_of_stemGrammar (bgateSide_grammar side j) (by decide)
  | cbp side => exact free_of_stemGrammar (cbp_grammar side) (by decide)
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) (by decide)
  | drp j => exact free_of_stemGrammar (drp_grammar j) (by decide)
  | fan side => exact free_of_stemGrammar (fan_grammar side) (by decide)
  | fup side => exact free_of_stemGrammar (fup_grammar side) (by decide)
  | leg j => exact free_of_stemGrammar (leg_grammar j) (by decide)
  | originGate j => exact free_of_stemGrammar (originGate_grammar j) (by decide)
  | originProbeRace j => exact free_of_stemGrammar (originProbeRace_grammar j) (by decide)
  | originRetCd j => exact free_of_stemGrammar (originRetCd_grammar j) (by decide)
  | originSeal j => exact free_of_stemGrammar (originSeal_grammar j) (by decide)
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) (by decide)
  | q6eStitch j => exact free_of_stemGrammar (q6eStitch_grammar j) (by decide)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) (by decide)
  | ret j => exact free_of_stemGrammar (ret_grammar j) (by decide)
  | retSide side j => exact free_of_stemGrammar (retSide_grammar side j) (by decide)
  | seed =>
    exact free_of_stemGrammar seed_grammar
      (by ((
              exact Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement.sep_chars_sound
                  (P := seedStems) (H := extraHeads) rfl rfl (by decide +kernel))))

theorem key_avoids (c : Char) (hc : c = ']' ∨ c = 'e') (j : Pass) :
    c ∉ (Tile.Construction.Passes.Tdn.Core.keyName j).toList := by
  have literalTDN : c ∉ ("TDN" : String).toList := by rcases hc with rfl | rfl <;> decide
  have literalLand : c ∉ ("Q6SER-land" : String).toList := by rcases hc with rfl | rfl <;> decide
  have nondigit : c.isDigit ≠ true := by rcases hc with rfl | rfl <;> decide
  unfold Tile.Construction.Passes.Tdn.Core.keyName
  split
  · rw [String.toList_append]
    intro member
    rcases List.mem_append.mp member with member | member
    · exact literalTDN member
    · exact nondigit (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit (j.val+1) c
        (by simpa using member))
  · exact literalLand

theorem key_length (j : Pass) : 2 ≤ (Tile.Construction.Passes.Tdn.Core.keyName
    j).toList.length := by
  unfold Tile.Construction.Passes.Tdn.Core.keyName
  split
  · rw [String.toList_append,List.length_append]
    have h : ("TDN" : String).toList.length = 3 := by decide
    rw [h]
    omega
  · decide

theorem ordinary_keyed (j : Pass) (p : Bool) (l : LR)
    (ordinary : NotShear l) (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) :
    ∃ base, spellT j p l = base ++ Tile.Construction.Passes.Tdn.Core.keyName j := by
  cases l <;> (try exact ordinary.elim) <;>
    (try exact (notReset rfl).elim) <;> (try exact (notLaunch rfl).elim)
  all_goals
    dsimp only [spellT,Tile.Construction.Passes.Tdn.Route.tailEdge,
        Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart,Tile.Construction.Passes.Tdn.Route.lowerEdge,
          Tile.Construction.Passes.Tdn.Route.westIn,
      Tile.Construction.Passes.Tdn.Route.westEdge,Tile.Construction.Passes.Tdn.Route.westArrive,
          Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge,Tile.Construction.Passes.Tdn.Route.routeLabel,
          Tile.Construction.Passes.Tdn.Route.keyed]
    exact ⟨_,rfl⟩

theorem ordinary_closed_ne {a : String} (closed :
    Tile.Construction.Prefix.EvenSourceLabels.Closed a)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (jf f : Fin 4) :
    Tile.Construction.Frames.Frozen.label jf a ≠ Tile.Construction.Frames.Frozen.label f
        (spellT j p l) := by
  intro equal
  have sourceSafe : Tile.Construction.Travel.TrvComponentOrient.FrameSafe a := Or.inl closed
  have querySafe := Tile.Construction.Passes.Tdn.ComponentOrient.route_fs j p l
    (Tile.Construction.Passes.Delay.SpellFaithful2.shallow_of_notShear ordinary)
  have same := (Tile.Construction.Travel.TrvComponentOrient.frame_eq sourceSafe querySafe equal).2
  obtain ⟨base,form⟩ := ordinary_keyed j p l ordinary notReset notLaunch
  have nonempty : (Tile.Construction.Passes.Tdn.Core.keyName j).toList ≠ [] := by
    intro empty
    have length := key_length j
    rw [empty] at length
    simp only [List.length_nil] at length
    omega
  unfold Tile.Construction.Prefix.EvenSourceLabels.Closed at closed
  rw [same,form,String.toList_append,List.getLast?_append_of_ne_nil _ nonempty] at closed
  exact key_avoids ']' (Or.inl rfl) j (List.mem_of_getLast? closed)

theorem ordinary_side0_ne (a : String)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (jf f : Fin 4) :
    Tile.Construction.Frames.Frozen.label jf (a ++ "#side0") ≠
        Tile.Construction.Frames.Frozen.label f (spellT j p l) := by
  intro equal
  have sourceSafe : Tile.Construction.Travel.TrvComponentOrient.FrameSafe (a ++ "#side0") :=
    Tile.Construction.Travel.TrvComponentOrient.fs_append a "#side0" (by decide) (by decide)
  have querySafe := Tile.Construction.Passes.Tdn.ComponentOrient.route_fs j p l
    (Tile.Construction.Passes.Delay.SpellFaithful2.shallow_of_notShear ordinary)
  have same := (Tile.Construction.Travel.TrvComponentOrient.frame_eq sourceSafe querySafe equal).2
  obtain ⟨base,form⟩ := ordinary_keyed j p l ordinary notReset notLaunch
  rw [form] at same
  have sourceSecond : (a ++ "#side0").toList.reverse[1]? = some 'e' := by
    rw [String.toList_append,List.reverse_append,
      List.getElem?_append_left (by decide : 1 < ("#side0" : String).toList.reverse.length)] <;>
      decide
  have querySecond : (base ++ Tile.Construction.Passes.Tdn.Core.keyName j).toList.reverse[1]? =
      (Tile.Construction.Passes.Tdn.Core.keyName j).toList.reverse[1]? := by
    rw [String.toList_append,List.reverse_append,
      List.getElem?_append_left (by rw [List.length_reverse]; have := key_length j; omega)]
  have second := congrArg (fun s : String => s.toList.reverse[1]?) same
  rw [sourceSecond,querySecond] at second
  exact key_avoids 'e' (Or.inr rfl) j
    (List.mem_reverse.mp (List.mem_of_getElem? second.symm))

theorem q6e_ordinary_ne (jf : Fin 4)
    (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).Index) (e : Direction 3)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).gen i e ≠
      some (Tile.Construction.Frames.Frozen.label f (spellT j p l)) := by
  intro equal
  obtain ⟨t,ht,d,a,face,render⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face jf i e _
      equal
  rcases Tile.Construction.Prefix.EvenSourceLabels.base_closed t ht d a face with closed | ⟨b,rfl⟩
  · exact ordinary_closed_ne closed j p l ordinary notReset notLaunch jf f render.symm
  · exact ordinary_side0_ne b j p l ordinary notReset notLaunch jf f render.symm

theorem ordinary_stem_ne {P : List String} {a : String}
    (sep : ∀ h ∈ P, Sep h Tile.Construction.Passes.Tdm.RouteRegistration.route_ordinary_heads)
    (source : StemIn P a) (j : Pass) (p : Bool) (l : LR)
    (ordinary : NotShear l) (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch)
    (jf f : Fin 4) :
    Tile.Construction.Frames.Frozen.label jf a ≠ Tile.Construction.Frames.Frozen.label f
        (spellT j p l) := by
  intro equal
  have incoming := route_ordinary_head j p l ordinary notReset notLaunch f
  rw [← equal] at incoming
  exact not_headIn_of_stemIn sep (source.append (Tile.Construction.Frames.Frozen.suffix jf))
      incoming

open Tile.Construction.Prefix.EvenSourceLabels in
theorem q6_closed (g : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Tile.Construction.Prefix.EvenSourceLabels.Closed (Tile.Construction.Prefix.Spelling.labelSpell
        g) := by
  cases g with
  | north port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.northPortSpell,Tile.Construction.Prefix.Spelling.northBase]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                                                         exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                             (by decide +kernel))))
  | guide p s port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                                                         exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                             (by decide +kernel))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    first | (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                    (by decide +kernel))) | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                                             (by (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))))

open Tile.Construction.Prefix.EvenSourceLabels in
theorem seal_closed (port : Tile.Construction.Prefix.SealLN.Port) :
    Tile.Construction.Prefix.EvenSourceLabels.Closed (Tile.Construction.Prefix.SealLN.spell
        port) := by
  cases port with
  | launch => exact (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped _).2
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell,Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    first | (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                    (by decide +kernel))) | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                                             (by (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))))

theorem z10_core_ordinary_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock)
    (e : Direction 3) (a : String) (face : t e = some a)
    (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (jf f : Fin 4) :
    Tile.Construction.Frames.Frozen.label jf a ≠ Tile.Construction.Frames.Frozen.label f
        (spellT j p l) := by
  rcases (Tile.Construction.FrameZero.Core.mem_core_stock t).mp ht with ht | ht | ht | ht | ht | ht
  · obtain ⟨s,b,q,source,hs,rfl⟩ := (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff
      t).mp ht
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_closed_ne (q6_closed g) j p l ordinary notReset notLaunch jf f
  · obtain ⟨r,rfl,_⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff e a t).mp
      (Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,face⟩)
    exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.coreE) (by decide)
      (Tile.Construction.Prefix.EvenStationForeign.wr_stem r e a face) j p l ordinary notReset
          notLaunch jf f
  · change t ∈ Tile.Construction.Prefix.Return.recipe.family.stock at ht
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at ht
    obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some a at face
    obtain ⟨port,_,rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.coreE) (by decide)
      (Tile.Construction.Prefix.EvenStationForeign.return_stem port) j p l ordinary notReset
          notLaunch jf f
  · obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some a at face
    obtain ⟨port,_,rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_closed_ne (seal_closed port) j p l ordinary notReset notLaunch jf f
  · rcases Tile.Construction.Prefix.EvenSourceLabels.probeStation_shape t ht e a face with shaped | ⟨base,_,rfl⟩
    · exact ordinary_closed_ne shaped.2 j p l ordinary notReset notLaunch jf f
    · exact ordinary_side0_ne base j p l ordinary notReset notLaunch jf f
  · exact ordinary_closed_ne (Tile.Construction.Prefix.EvenSourceLabels.reset_shaped t ht e a
      face).2
      j p l ordinary notReset notLaunch jf f

theorem z10b_ordinary_ne (jf : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b jf)).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f (spellT j p l)) := by
  intro equal
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  obtain ⟨a,source,render⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound jf
      i e _ equal
  rcases source with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
  · exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.SDe) (by (open Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                          exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                              (by decide +kernel))))
      (Tile.Construction.Prefix.EvenStationForeign.seed_stem _
          (Tile.Construction.Family.Family.gen_mem_stock _ i) _ a hi)
      j p l ordinary notReset notLaunch jf f render
  · exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.SDe) (by (open Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                          exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                              (by decide +kernel))))
      (Tile.Construction.Prefix.EvenStationForeign.drop_stem _
          (Tile.Construction.Family.Family.gen_mem_stock _ i) _ a hi)
      j p l ordinary notReset notLaunch jf f render
  · exact z10_core_ordinary_ne _ (Tile.Construction.Family.Family.gen_mem_stock _ i) _ a hi
      j p l ordinary notReset notLaunch jf f render

theorem nonF_ordinary_ne (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ k, fam ≠ .f k)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f (spellT j p l)) := by
  by_cases even : ∃ jf, fam = .q6e jf
  · obtain ⟨jf,rfl⟩ := even
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact q6e_ordinary_ne jf i e j p l ordinary notReset notLaunch f
  by_cases z : ∃ jf, fam = .z10b jf
  · obtain ⟨jf,rfl⟩ := z
    exact z10b_ordinary_ne jf u hu e j p l ordinary notReset notLaunch f
  exact regular_nonF_ordinary_ne fam nonF
    (by intro jf h; exact even ⟨jf,h⟩) (by intro jf h; exact z ⟨jf,h⟩)
    u hu e j p l ordinary notReset notLaunch f

theorem q6e_shear_ne (jf : Fin 4)
    (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).Index)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (k : Nat) (f : Fin 4) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).gen i e ≠
      some (Tile.Construction.Frames.Frozen.label f (spellT j p (.shear l k))) := by
  intro equal
  obtain ⟨head,member,tail,shape⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem jf i e _
      equal
  have all : ∀ h ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
      Sep (String.ofList h) ["c43-r1-shear[tdn,"] := by decide
  have incoming : HeadIn ["c43-r1-shear[tdn,"]
      (Tile.Construction.Frames.Frozen.label f (spellT j p (.shear l k))) := by
    apply HeadIn.append
    apply HeadIn.of_stemIn
    dsimp only [spellT,Tile.Construction.Passes.Tdn.Core.shearSpelling]
    repeat (first | (exact StemIn.lit (by decide)) | apply StemIn.append)
  exact not_headIn_of_sep (all head member) (by rw [← shape]; exact incoming)

theorem nonF_shear_ne (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (l : LR) (k : Nat) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f (spellT j p (.shear l k))) := by
  by_cases even : ∃ jf, fam = .q6e jf
  · obtain ⟨jf,rfl⟩ := even
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact q6e_shear_ne jf i e j p l k f
  by_cases z : ∃ jf, fam = .z10b jf
  · obtain ⟨jf,rfl⟩ := z
    exact z10b_shear_ne jf u hu e j p l k f
  intro face
  exact regular_extra_free fam nonF
    (by intro jf h; exact even ⟨jf,h⟩) (by intro jf h; exact z ⟨jf,h⟩)
    u hu e _ face (shear_head j p l k f)

theorem nonQ6E_reset_ne (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ jf, fam ≠ .f jf) (notEven : ∀ jf, fam ≠ .q6e jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (e : Direction 3) (j : Pass) (p : Bool) (f : Fin 4) :
    u e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.resetStart j p)) := by
  by_cases z : ∃ jf, fam = .z10b jf
  · obtain ⟨jf,rfl⟩ := z
    exact z10b_reset_ne jf u hu e j p f
  intro face
  exact regular_extra_free fam nonF notEven (by intro jf h; exact z ⟨jf,h⟩)
    u hu e _ face (reset_head j p f)

/-- Actual original receiving entry, all nonreset branches. -/
theorem nonF_nonreset_ne (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4) :
    u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (spellT j p (inLabR en))) := by
  by_cases ordinary : NotShear (inLabR en)
  · exact nonF_ordinary_ne fam nonF u hu _ j p (inLabR en)
      ordinary notReset (actual_not_launch en hen) f
  cases label : inLabR en with
  | shear l k =>
    simpa only [label] using nonF_shear_ne fam nonF u hu
      (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) j p l k f
  | missing =>
    have impossible : False := by
      simpa only [label,Shallow] using (actual_receiving_domain en hen).1
    exact impossible.elim
  | _ => exact (ordinary (by simp only [label,NotShear])).elim

/-- Complete complementary reduction. The surviving equation is literally the
DS-owned sourceFamily reset query, with its original same-u generator witness.
No missing result is assumed and no whole-stock exclusion is claimed. -/
theorem nonF_route_residual (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ actualE) (f : Fin 4)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellT j p (inLabR en)))) :
    ∃ jf : Fin 4, fam = .q6e jf ∧ inLabR en = .resetStart ∧ en.ind = ym ∧
      ∃ i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).Index,
        u = (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).gen i ∧
        (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).gen i
            (Tile.Construction.Travel.TrvStationOrient.rot f ym) =
          some
              (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.resetStart
              j p)) := by
  by_cases reset : inLabR en = .resetStart
  · have entry := Tile.Construction.Passes.Tdm.RouteRegistration.reset_entry_eq en hen reset
    have direction : en.ind = ym := by rw [entry] <;> rfl
    have resetFace : u (Tile.Construction.Travel.TrvStationOrient.rot f ym) =
        some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.resetStart
            j p)) := by
      simpa only [direction,reset,spellT] using face
    by_cases even : ∃ jf, fam = .q6e jf
    · obtain ⟨jf,rfl⟩ := even
      change u ∈ (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).stock at hu
      obtain ⟨i,source⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
      refine ⟨jf,rfl,reset,direction,i,source.symm,?_⟩
      rw [source]
      exact resetFace
    · exact (nonQ6E_reset_ne fam nonF (by intro jf h; exact even ⟨jf,h⟩)
        u hu (Tile.Construction.Travel.TrvStationOrient.rot f ym) j p f resetFace).elim
  · exact (nonF_nonreset_ne fam nonF u hu j p en hen reset f face).elim

end Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- The remaining catalogue reset equation is exactly the checked original
Q6E source-generator receiving exclusion. No caller residual is required. -/
theorem nonF_route_ne_proof (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
        (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ actualE) (f : Fin 4) :
    u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en))) := by
  intro face
  obtain ⟨jf,_,_,_,i,_,reset⟩ :=
    CatalogueComplement.nonF_route_residual fam nonF u hu j p en hen f face
  exact Tile.Construction.Prefix.EvenTdnReset.q6e_tdn_reset_ne jf f j p i reset

end Tile.Construction.Passes.Tdn.RouteReceiving



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdn in
open Tile.Construction.Passes.Tdn.RouteReceiving in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdn.Core (Pass) in
open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL spellT) in
open Tile.Construction.Passes.Tdn.StructJ (tag entsN spellN spellG) in
open Tile.Construction.Passes.Tdn.RouteOrient (rTile) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (zm xp) in
open Tile.Construction.Passes.Tdn.Core (Pass) in
open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab readerTileL) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN spellG) in
open Tile.Construction.Passes.Tdn.StationOrient (strTile) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT) in
open Tile.Construction.Passes.Tdn.Core (Pass) in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Lift.SpellFaithful (NotShear) in
open Tile.Construction.Family.OwnedCore in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (zm) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT) in
open Tile.Construction.Passes.Tdn.Core (Pass) in
open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow) in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamGroupA in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.OwnedFamCbp in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
theorem solution :
    ∀ (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ jf, fam ≠ .f jf)
    (u : PhysicalTile 3 String) (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
        (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ actualE) (f : Fin 4),
    u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en))) :=
  @Tile.Construction.Passes.Tdn.RouteReceiving.nonF_route_ne_proof
end
