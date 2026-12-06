-- Prove2me | solution 1 for Tile.Construction.Labels.ForeignIntakeDisjoint.foreign_lane_window
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:51:49.488864+00:00
-- url     : https://prove2.me/submissions/8f119824-1327-48fb-9782-f7c2ea703d27

import Theorems.hex_b3.hex_9a.Thm_Tile_Construction_Labels_ForeignIntakeGeometry_o_cross_window
import Definitions.hex_91.hex_e0.Def_Tile_Construction_Head_EvenTemplates
import Theorems.hex_63.hex_9f.Thm_Tile_Construction_Labels_ForeignIntakeGeometry_foreign_edge
import Theorems.hex_42.hex_50.Thm_Tile_Construction_Intake_ReceiverCube_receiverCube
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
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
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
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
import Mathlib.Tactic
import Mathlib.Tactic.NormNum.Result
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Ext
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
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
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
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
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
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
import Mathlib.Tactic.Tauto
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Data.Nat.Nth

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

/-- The station row fits inside half a block: `32L + 20 < H`. -/
theorem width_lt_half (n : ℕ) : 32 * Lz n + 20 < 17 * hz n + 170 := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold Lz hz
  omega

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

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

/-- Moving to the neighbour block in direction `f`. -/
theorem at_recv (n : ℕ) (b : Position 3) (f : Fin 4) (w : Pt) :
    at_ n b w = at_ n (b + vec (dirOf f)) (recv (Tile.Construction.Model.Scale.scaleR5 n) f w) := by
  funext k
  simp only [at_, scaleInt_eq, recv, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Native.RetentionNotch
section

set_option autoImplicit false

namespace Tile.Construction.Native.RetentionNotch

open Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- **Only TDN_12 reaches the notch** (affine, pass index explicit, every `n`, all
four sides, box templates).  A crossing cell outside its sender at receiver depth
at least 113 is a cell of the last TDN pass of chain 0, 1 or 3, at depth
`97 + u.y`, so `u.y ≥ 16`. -/
theorem notch_is_tdn12 (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side))
    (hd : 113 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side))) :
    ((s = .c0tdn ∧ i = 11) ∨ (s = .c1tdn ∧ i = 8) ∨ (s = .c3tdn ∧ i = 2)) ∧
      depthOf (Tile.Construction.Model.Repr.halfScale n) (face side s)
        (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
            (rot ((leg n s).place i u) side)) =
          97 + u.2.1 ∧
      16 ≤ u.2.1 := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout hd ⊢
  rw [hc] at hd ⊢
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, depthOf, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout hd ⊢ <;>
    omega

end Tile.Construction.Native.RetentionNotch



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

/-- On `Tile.Construction.Encoding.GridLayout.slice` the planar step embeds as `vec (dirOf s)`. -/
theorem embed_sideStep (s : Side) : slice.embed (sideStep s) = vec (dirOf s) := by
  fin_cases s <;> (funext k; fin_cases k <;> rfl)

/-- **The destination is the geometric neighbour across the face** used by
`Tile.Construction.Chain.RetentionCommit.transit_strip`. -/
theorem embed_destination (e : Edge) :
    slice.embed (destination e) = slice.embed e.1 + vec (dirOf e.2) := by
  simp only [destination, Position.translate, map_add, embed_sideStep]
  exact add_comm _ _

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Model.ServiceModel
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (Tile.Construction.Chain.RetentionCommit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Invariant.RootOwnership
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.RootOwnership

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

noncomputable section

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

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Layout

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Layout

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The slice embedding is injective (it has a left inverse). -/
theorem embed_injective : Function.Injective (Tile.Construction.Encoding.GridLayout.slice.embed) :=
  Tile.Construction.Encoding.GridLayout.slice.project_embed.injective

end

end Tile.Construction.Invariant.RootOwnership



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem at_inj (n : ℕ) (D : Position 3) {w w' : Tile.Construction.Model.Scale.Pt}
    (h : at_ n D w = at_ n D w') :
    w = w' := by
  rw [← Tile.Construction.Model.ServiceModel.centred_at n D w, h,
      Tile.Construction.Model.ServiceModel.centred_at]

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem rot_mod (u : Pt) (s : ℕ) : Tile.Construction.Model.Scale.rot u s =
    Tile.Construction.Model.Scale.rot u (s % 4) := by
  unfold Tile.Construction.Model.Scale.rot; rw [Nat.mod_mod]

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame turnPoint ptOf)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (prog PK)

theorem chainOf_length (n : ℕ) (bay : Fin 3) : (chainOf n bay).length = len bay := by
  fin_cases bay <;> rfl

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

/-- **CrossFace** (§2.3): if a crossing site's leg is a leg of the chain of bay `bay`, the site
crosses the face of that chain (`faceIdx (slotSite bay)`: `0, 1, 3`). -/
theorem crossFace (n : ℕ) (bay : Fin 3) {l : ChainLeg} (hl : l ∈ chainOf n bay) {s' : Site}
    (hs : Tile.Construction.Chain.CrossSplit.siteLeg n s' = l) :
    Tile.Construction.Chain.RetentionCommit.faceIdx s' =
        Tile.Construction.Chain.RetentionCommit.faceIdx
        (Tile.Construction.Model.ServiceInstallLayout.slotSite bay) := by
  subst hs
  fin_cases bay <;> cases s' <;>
    simp [chainOf, chain0, chain1, chain3, Tile.Construction.Chain.CrossSplit.siteLeg]
        at hl ⊢ <;> rfl

/-- CrossFace in the form of `Tile.Construction.Chain.RetentionCommit.face`: the face of the
crossing is the exit side of the bay. -/
theorem crossFace_exit (n : ℕ) (bay : Fin 3) {l : ChainLeg} (hl : l ∈ chainOf n bay) {s' : Site}
    (hs : Tile.Construction.Chain.CrossSplit.siteLeg n s' = l) (side : Fin 4) :
    Tile.Construction.Chain.RetentionCommit.face side s' =
        Tile.Construction.Model.ServiceInstallLayout.exitSide side bay := by
  simp only [Tile.Construction.Chain.RetentionCommit.face,
      Tile.Construction.Model.ServiceInstallLayout.exitSide, crossFace n bay hl hs]

theorem chainLegAt_mem_chainOf (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    chainLegAt n bay idx ∈ chainOf n bay := by
  have h' : idx < (chainOf n bay).length := by rw [chainOf_length]; exact h
  unfold chainLegAt; rw [List.getD_eq_getElem _ _ h']; exact List.getElem_mem h'

end Tile.Construction.Passes.Out.OutgoingLegs



end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

theorem place_mod (n : ℕ) (b : Position 3) (s : ℕ) (v : Tile.Construction.Model.Scale.Pt) :
    Tile.Construction.Chain.RetentionHome.place n b s v =
        Tile.Construction.Chain.RetentionHome.place n b (s % 4) v := by
  unfold Tile.Construction.Chain.RetentionHome.place; rw
      [Tile.Construction.Passes.Out.OutgoingFrames.rot_mod v s]

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Labels.ForeignIntakeGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Actual

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

omit materials

/-- The actual foreign coincidence is outside its dispatch root's owner cube. -/
theorem foreign_outside (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hp : (history.placement o).position = r.move.1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender := by
  intro he
  have hn := (ancestry.registration o).node_eq
  rw [hx] at hn
  have hxpos : x.position = (history.placement o).position := congrArg Prod.fst hn
  have hc := Tile.Construction.Intake.ReceiverCube.receiverCube c r
  rw [← hp,← hxpos,he] at hc
  have howner : x.owner = ρ.word.sender := by
    obtain ⟨-,-,s,-,idx,i,-,hsend,-⟩ := hO
    exact hsend
  exact hne (howner.trans (embed_injective hc))

end Actual

section ActualEdge

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

end ActualEdge

end

end Tile.Construction.Labels.ForeignIntakeGeometry

open Tile.Construction.Labels.ForeignIntakeGeometry in
#print axioms o_cross_window

open Tile.Construction.Labels.ForeignIntakeGeometry in
#print axioms foreign_edge



end

-- source: Tile.Construction.Labels.ForeignIntakeDisjoint
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeDisjoint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Exact depth of a structural lane cell on its selected incoming face. -/
theorem lane_depth (n : Nat) (side : Fin 4) (q : Position 3) :
    Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n) side
        (Tile.Construction.Intake.Lane.lanePt n side q) = q 1 + 114 := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  fin_cases side <;>
    simp only [Tile.Construction.Native.RetentionNotch.depthOf,Tile.Construction.Intake.Lane.lanePt,
        Tile.Construction.Model.ServiceInstallLayout.rotSide,
      Tile.Construction.Model.ServiceInstallLayout.gY] <;> rw [hH] <;> ring

section ActualLane

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

/-- The actual foreign crossing window at an intake lane point of height
at least -1 is one of the three final TDN windows. -/
theorem foreign_lane_window_proof (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hr : r ∈ Tile.Construction.Progress.CaseHeadNoClaim.intakeRoles
        hcode hseed c)
    (hp : (history.placement o).position = r.move.1)
    (q : Position 3) (hq : r.move.1 = c.place q) (hy : -1 ≤ q 1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    ∃ (s idx i : Nat) (site : Tile.Construction.Chain.RetentionHome.Site),
      At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
      Tile.Construction.Chain.CrossSplit.siteLeg code.tiles.length site=chainLegAt code.tiles.length
          bay idx ∧
      (Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).lo≤(i : Int) ∧
      (i : Int)≤(Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).hi ∧
      Tile.Construction.Head.EvenTemplates.IsFinal site (i : Int) ∧
      x.position=Tile.Construction.Chain.RetentionHome.place code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
        ((Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).place (i : Int)
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) := by
  have hedge := Tile.Construction.Labels.ForeignIntakeGeometry.foreign_edge ancestry materials o x
      hx c r hne hr hp hO
  have hout := Tile.Construction.Labels.ForeignIntakeGeometry.foreign_outside ancestry o x hx c r
      hne hp hO
  obtain ⟨s,idx,i,site,hs,hAt,hsite,hlo,hhi,hbox,hpos⟩ :=
    Tile.Construction.Labels.ForeignIntakeGeometry.o_cross_window hO hout
  let sd : Fin 4 := ⟨s % 4,Nat.mod_lt _ (by norm_num)⟩
  have hsd : sd = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side := by
    apply Fin.ext
    change s % 4 = _
    rw [← hs,ρ.frame_eq]
  have hf : Tile.Construction.Chain.RetentionCommit.face sd site =
      Tile.Construction.Model.ServiceInstallLayout.opp c.side := by
    rw [crossFace_exit code.tiles.length bay
      (chainLegAt_mem_chainOf code.tiles.length bay hAt.1) hsite sd,hsd]
    exact congrArg Prod.snd hedge
  have hdBlock : Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender +
      Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Chain.RetentionCommit.dirOf
          (Tile.Construction.Chain.RetentionCommit.face sd site)) =
      Tile.Construction.Encoding.GridLayout.slice.embed c.receiver := by
    have hface := crossFace_exit code.tiles.length bay
      (chainLegAt_mem_chainOf code.tiles.length bay hAt.1) hsite sd
    rw [hsd] at hface
    rw [hsd,hface,← Tile.Construction.Model.ServiceInstallLayout.embed_destination
      (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay),
      hedge,(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  have hnot : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale code.tiles.length)
      (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg
          code.tiles.length site).place (i : Int)
        (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) (s % 4)) := by
    intro hin
    apply hout
    rw [hpos,place_mod,Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at _ _ hin
  have hpoint := hpos
  rw [place_mod,Tile.Construction.Chain.RetentionCommit.place_eq_at,
    Tile.Construction.Chain.RetentionCommit.at_recv code.tiles.length _
        (Tile.Construction.Chain.RetentionCommit.face sd site),hdBlock] at hpoint
  have hn := (ancestry.registration o).node_eq
  rw [hx] at hn
  have hxpos : x.position = (history.placement o).position := congrArg Prod.fst hn
  have heq : Tile.Construction.Chain.RetentionCommit.recv
      (Tile.Construction.Model.Scale.scaleR5 code.tiles.length)
      (Tile.Construction.Chain.RetentionCommit.face sd site)
      (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg
          code.tiles.length site).place (i : Int)
        (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) (s % 4)) =
      Tile.Construction.Intake.Lane.lanePt code.tiles.length
          (Tile.Construction.Model.ServiceInstallLayout.opp c.side) q := by
    apply Tile.Construction.Intake.Bands.at_inj code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
    exact hpoint.symm.trans (hxpos.trans (hp.trans (hq.trans (by
      unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
      rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
      rfl))))
  have hd : 113 ≤ Tile.Construction.Native.RetentionNotch.depthOf
      (Tile.Construction.Model.Repr.halfScale code.tiles.length)
      (Tile.Construction.Chain.RetentionCommit.face sd site)
      (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5
          code.tiles.length) (Tile.Construction.Chain.RetentionCommit.face sd site)
        (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg
            code.tiles.length site).place (i : Int)
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) sd.val)) := by
    rw [heq,hf,lane_depth]
    omega
  have hfin := (Tile.Construction.Native.RetentionNotch.notch_is_tdn12 code.tiles.length sd site
      (i : Int)
    (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1) hlo hhi hbox hnot hd).1
  exact ⟨s,idx,i,site,hAt,hsite,hlo,hhi,hfin,hpos⟩

omit materials

include materials

end ActualLane

end

end Tile.Construction.Labels.ForeignIntakeDisjoint



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Labels in
open Tile.Construction.Labels.ForeignIntakeDisjoint in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Out.OutgoingEnvelope in
open Tile.Construction.Passes.Out.OutgoingLegs in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {st : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history} (ancestry : AuthenticatedAncestry raw) (materials : SourceMaterial.AuthenticatedMaterials ancestry) (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hr : r ∈ Tile.Construction.Progress.CaseHeadNoClaim.intakeRoles
        hcode hseed c)
    (hp : (history.placement o).position = r.move.1)
    (q : Position 3) (hq : r.move.1 = c.place q) (hy : -1 ≤ q 1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x),
    ∃ (s idx i : Nat) (site : Tile.Construction.Chain.RetentionHome.Site),
      At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
      Tile.Construction.Chain.CrossSplit.siteLeg code.tiles.length site=chainLegAt code.tiles.length
          bay idx ∧
      (Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).lo≤(i : Int) ∧
      (i : Int)≤(Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).hi ∧
      Tile.Construction.Head.EvenTemplates.IsFinal site (i : Int) ∧
      x.position=Tile.Construction.Chain.RetentionHome.place code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
        ((Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).place (i : Int)
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) :=
  @Tile.Construction.Labels.ForeignIntakeDisjoint.foreign_lane_window_proof
end
