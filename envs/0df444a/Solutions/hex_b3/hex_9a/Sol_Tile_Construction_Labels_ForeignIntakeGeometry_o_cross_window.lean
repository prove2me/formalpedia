-- Prove2me | solution 1 for Tile.Construction.Labels.ForeignIntakeGeometry.o_cross_window
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T18:00:51.963379+00:00
-- url     : https://prove2.me/submissions/83ba2c27-25cb-4e30-a815-34b4213f955c

import Definitions.hex_c7.hex_02.Def_Tile_Construction_Chain_CrossSplit
import Theorems.hex_69.hex_80.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_std_piece_box
import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
import Theorems.hex_f1.hex_48.Thm_Tile_Construction_Passes_Delay_Cube_delay_moves_box
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Mathlib.Data.List.Chain
import Mathlib.Tactic.IntervalCases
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
import Init.Data.List.FinRange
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
import Mathlib.Tactic.NormNum.Result
import Init.Classical
import Init.Control.Id
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Ext
import Init.SizeOf
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Init.Data.List.BasicAux
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Util
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Notation
import Mathlib.Order.SetNotation
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.System.IO
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Option.NAry
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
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

-- source: Tile.Construction.Passes.Delay.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Word

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Transducer

theorem run_length : ∀ (s : DState) (w : List Bool),
    (run s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp [run, run_length (delta s b).2 w]

theorem stageRow_length (w : List Bool) : ∀ g,
    (stageRow w g).length = w.length
  | 0 => rfl
  | g + 1 => by simp [stageRow, run_length, stageRow_length w g]

end Tile.Construction.Passes.Delay.Word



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

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.Footprint
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Footprint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.Construction.Model.Scale (Pt rot rot1)

section Legs

variable (n : ℕ)

local notation "P" => Tile.Construction.Model.Scale.px (Lz n)

local notation "h" => hz n

local notation "R" => Rz n

local notation "L" => Lz n

local notation "Y" => yF n

local notation "D" => dlyLast n

end Legs

/-- `dlyLast` bounds: `17·D ≤ 32(L-1) + 16`. -/
theorem dlyLast_le (n : ℕ) : 17 * dlyLast n ≤ 32 * (Lz n - 1) + 16 := by
  unfold dlyLast; omega

end Tile.Construction.Chain.Footprint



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

-- source: Tile.Construction.Chain.DelayBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.DelayBox

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.Stage

open Tile.Construction.Passes.Delay.Word (passKey)

section Pieces

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}

end Pieces

section Rounds

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

omit hw hL in
/-- **The pass count**: the stage's passes are `0, …, p_{L-1}`, with
`p_{L-1} = ⌈32(L - 1)/17⌉ = ⌊(32(L - 1) + 16)/17⌋`. -/
theorem lastPass_eq : lastPass w = (32 * (w.length - 1) + 16) / 17 := rfl

omit hw hL in
/-- The pass count agrees with `Tile.Construction.Chain.Footprint.dlyLast` whenever the word has the
R5 word length. -/
theorem lastPass_eq_dlyLast (n : ℕ) (hn : w.length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (lastPass w : ℤ) = Tile.Construction.Chain.Footprint.dlyLast n := by
  have h1 : 1 ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
    have := (Tile.Construction.Chain.Footprint.params n).2.2.2.2.2
    unfold Tile.Construction.Chain.RetentionHome.Lz at this
    omega
  rw [lastPass_eq, hn, Tile.Construction.Chain.Footprint.dlyLast,
      Tile.Construction.Chain.RetentionHome.Lz]
  omega

end Rounds

section Sched

variable {S : System 3 Label} {μ : Mode} {p0 : Parity} {w : List Bool}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end Sched

end Tile.Construction.Chain.DelayBox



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

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Chain.CrossSplit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSplit

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.TemplatesAll (chainTemplates)

open Tile.Construction.Chain.RetentionHome (Lz hz Leg Leg.place Site leg PassTemplates outCells r5Transit place)

open Tile.Construction.Chain.RetentionCommit (InCube place_eq_at blockIndex_at)

open Tile.Construction.Model.ServiceInstallLayout (slice portOwn)

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- The site leg places pass `i` exactly as the crossing leg does. -/
theorem siteLeg_place (n : ℕ) (s : Site) (i : ℤ) (u : Pt) :
    (siteLeg n s).leg.place i u = (leg n s).place i u := by
  cases s <;> rfl

theorem chain0_split (n : ℕ) : ∀ l ∈ chain0 n, LegSplit n l := by
  simp only [chain0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (4 : ℤ) ≤ i
            · right
              refine ⟨Site.c0tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

theorem chain1_split (n : ℕ) : ∀ l ∈ chain1 n, LegSplit n l := by
  simp only [chain1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (1 : ℤ) ≤ i
            · right
              refine ⟨Site.c1tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

theorem chain3_split (n : ℕ) : ∀ l ∈ chain3 n, LegSplit n l := by
  simp only [chain3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (hz n + 14) ≤ i
            · right
              refine ⟨Site.c3stage4, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (0 : ℤ) ≤ i
            · right
              refine ⟨Site.c3stage5, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (0 : ℤ) ≤ i
            · right
              refine ⟨Site.c3tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

/-- **Every own-chain pass stays home or is a crossing-site pass** (every `n`, side,
leg, pass, template cell in the leg's box). -/
theorem chain_split (n : ℕ) (side : Fin 4) {l : ChainLeg} (hl : l ∈ chainLegs n)
    {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Pt} (hu : kindBox n l.kind u) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (rot (l.leg.place i u) side) ∨
      ∃ s, siteLeg n s = l ∧ (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi := by
  simp only [chainLegs, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact chain0_split n l hl side i u hlo hhi hu
  · exact chain1_split n l hl side i u hlo hhi hu
  · exact chain3_split n l hl side i u hlo hhi hu

end Tile.Construction.Chain.CrossSplit

open Tile.Construction.Chain.CrossSplit in
#print axioms passTemplates

open Tile.Construction.Chain.CrossSplit in
#print axioms chain_split



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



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

theorem vec_ptOf (p : Position 3) : vec (ptOf p) = p := by
  funext k; fin_cases k <;> rfl

theorem rot_mod (u : Pt) (s : ℕ) : Tile.Construction.Model.Scale.rot u s =
    Tile.Construction.Model.Scale.rot u (s % 4) := by
  unfold Tile.Construction.Model.Scale.rot; rw [Nat.mod_mod]

theorem rot_add (a b : Pt) (s : ℕ) :
    Tile.Construction.Model.Scale.rot (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) s =
      ((Tile.Construction.Model.Scale.rot a s).1 + (Tile.Construction.Model.Scale.rot b s).1,
          (Tile.Construction.Model.Scale.rot a s).2.1 + (Tile.Construction.Model.Scale.rot b s).2.1,
        (Tile.Construction.Model.Scale.rot a s).2.2 + (Tile.Construction.Model.Scale.rot b
            s).2.2) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Tile.Construction.Model.Scale.rot1] <;> ring

theorem rot_rot (u : Pt) (j s : ℕ) :
    Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot u j) s =
        Tile.Construction.Model.Scale.rot u (j + s) := by
  unfold Tile.Construction.Model.Scale.rot
  rw [← Function.iterate_add_apply]
  have hp : ∀ m, Tile.Construction.Model.Scale.rot1^[m] u =
      Tile.Construction.Model.Scale.rot1^[m % 4] u := by
    intro m
    obtain ⟨x, y, z⟩ := u
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [Function.iterate_add_apply]
    have h4 : ∀ q, Tile.Construction.Model.Scale.rot1^[4 * q] (x, y, z) = (x, y, z) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by ring, Function.iterate_add_apply, ih]
        simp [Tile.Construction.Model.Scale.rot1]
    rw [h4]
  rw [hp (s % 4 + j % 4), Nat.add_comm (s % 4), ← Nat.add_mod]

/-- The block placement is affine. -/
theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (a c : Pt) :
    place n b s (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2) =
      Position.translate (place n b s a) (vec (Tile.Construction.Model.Scale.rot c s)) := by
  funext k
  simp only [place, Position.translate, Pi.add_apply, rot_add]
  fin_cases k <;> simp [vec] <;> ring

/-- **A leg frame places a local point at its chain-leg cell.** -/
theorem legFrame_place (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) (p : Position 3) :
    (legFrame n b s ℓ i).place p = place n b s (ℓ.place i (ptOf p)) := by
  have hsplit : ℓ.place i (ptOf p) =
      ((ℓ.place i (0, 0, 0)).1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).1,
        (ℓ.place i (0, 0, 0)).2.1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.1,
        (ℓ.place i (0, 0, 0)).2.2 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.2) := by
    unfold Leg.place
    simp only [add_zero]
    rw [show (ℓ.ox + (ptOf p).1, ℓ.y + 17 * i + (ptOf p).2.1, ℓ.z + ℓ.dz * i + (ptOf p).2.2) =
      ((ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).1 + (ptOf p).1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.1 + (ptOf p).2.1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.2 + (ptOf p).2.2) from rfl, rot_add]
    simp only
    ring_nf
  have hv : vec (Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j)
      s) =
      (Tile.Construction.Native.QT.rhoPow ((ℓ.j + s) % 4)).rotatePosition p := by
    rw [rot_rot, vec_rot, vec_ptOf]
  rw [hsplit, place_add, hv]
  rfl

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **Next pass of a leg**: shifting a pass frame by `(0, 17k, dz·k)` gives pass `i + k`. -/
theorem legFrame_advance (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i k : ℤ) :
    (legFrame n b s ℓ i).shift (Tile.Checker.TreeStock.pos 0 (17 * k) (ℓ.dz * k)) =
      legFrame n b s ℓ (i + k) := by
  refine eq_legFrame (fun p => ?_) rfl
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply]
  congr 2 <;> simp [Tile.Checker.TreeStock.pos] <;> ring

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

/-- A DELAY run entered at pass 0 of a `dz = 0` leg is at pass `generation` of it. -/
theorem delay_frame (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0) (hdz : ℓ.dz = 0) :
    run.frame = legFrame n b s ℓ run.generation := by
  have h := legFrame_advance n b s ℓ 0 run.generation
  rw [hdz, zero_mul, zero_add] at h
  rw [← h, ← hF]
  rfl

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Delay.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube)

/-- A quarter turn keeps a centred point with `|x|, |y| < H` and `-H < z < H` in the cube. -/
theorem inCube_rot (H : ℤ) (w : Pt) (s : ℕ) (hx : -H < w.1 ∧ w.1 < H)
    (hy : -H < w.2.1 ∧ w.2.1 < H) (hz : -H ≤ w.2.2 ∧ w.2.2 < H) :
    InCube H (Tile.Construction.Model.Scale.rot w s) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := w
  unfold Tile.Construction.Model.Scale.rot InCube
  rcases h with h | h | h | h <;> rw [h] <;> simp [Tile.Construction.Model.Scale.rot1]
                                              at hx hy hz ⊢ <;> omega

/-- **DelayCube, the placement half**: every point of the repaired box at an admissible
generation of a DELAY leg lies in the sender cube. -/
theorem delay_leg_cube (n : ℕ) (b : Position 3) (s : ℕ) {ℓ : Leg} (hℓ : ℓ ∈ delayLegs n)
    {g : ℤ} (hg0 : 0 ≤ g) (hg : 17 * g ≤ 32 * Lz n - 16) {u : Pt} (hu : dlyBoxR n u) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (place n b s (ℓ.place g u)) = b := by
  rw [Tile.Construction.Chain.RetentionCommit.place_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  obtain ⟨hH, hsc, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  obtain ⟨x, y, z⟩ := u
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
  simp only at h1 h2 h3 h4 h5 h6
  simp only [delayLegs, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  apply inCube_rot <;> rw [hH] <;>
    rcases hℓ with rfl | rfl | rfl | rfl <;>
    simp [Leg.place, Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Model.Scale.px, Tile.Construction.Chain.Footprint.T31,
      Tile.Construction.Chain.Footprint.T32] <;> omega

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

end Pieces

end Tile.Construction.Passes.Delay.Cube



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

theorem chainLegAt_mem (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    chainLegAt n bay idx ∈ chainLegs n := by
  have h' : idx < (chainOf n bay).length := by rw [chainOf_length]; exact h
  have hm : chainLegAt n bay idx ∈ chainOf n bay := by
    unfold chainLegAt; rw [List.getD_eq_getElem _ _ h']; exact List.getElem_mem h'
  fin_cases bay <;> simp only [chainLegs, List.mem_append] <;> simp only [chainOf] at hm <;> tauto

theorem legAt_lo (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) : (legAt n bay idx).lo =
    0 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *)))

theorem kind_std (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) :
    (chainLegAt n bay idx).kind = .std := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> first | rfl | exact absurd rfl (hd _)

theorem out_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .out) :
    idx = 0 ∧ (legAt n bay idx).hi = 0 ∧ (legAt n bay idx).dz = 0 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem lift_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .lift) :
    idx = 1 ∧ (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = 7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem dly_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    (legAt n bay idx).hi = dlyLast n ∧ (legAt n bay idx).dz = 0 ∧
      legAt n bay idx ∈ Tile.Construction.Passes.Delay.Cube.delayLegs n := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [Tile.Construction.Passes.Delay.Cube.delayLegs]

theorem tdm_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .tdm j) :
    (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem tdn_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    idx + 1 = len bay ∧ (legAt n bay idx).hi = 11 - (tdnOff bay : ℤ) ∧ (legAt n bay idx).dz =
        -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [tdnOff, len, segs]

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

/-- TRAVEL legs: pass range `[0, V_j]` (`V_j = stageVal n k j`), no `z` step. -/
theorem trv_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    j < (chainVals n (chainK bay)).length ∧
      (legAt n bay idx).hi = (stageVal n (chainK bay) j : ℤ) ∧ (legAt n bay idx).dz = 0 := by
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs
       subst hs
       refine ⟨?_, ?_, rfl⟩
       · simp [chainVals, Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId]
       · rw [Tile.Construction.Travel.Word.stageVal_eq_chain n _ _
           (by simp [chainVals, Tile.Construction.Model.Scale.counters,
               Tile.Construction.Passes.Fan.StructuralWord.chainId])]
         simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, chainVals,
             Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId, Rz, hz,
               Tile.Construction.Model.Scale.heightR5]
         all_goals omega)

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

theorem not_dly_out {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .out) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_lift {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .lift) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_trv {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .trv j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_tdm {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .tdm j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

end Handoff

theorem place_mod (n : ℕ) (b : Position 3) (s : ℕ) (v : Tile.Construction.Model.Scale.Pt) :
    Tile.Construction.Chain.RetentionHome.place n b s v =
        Tile.Construction.Chain.RetentionHome.place n b (s % 4) v := by
  unfold Tile.Construction.Chain.RetentionHome.place; rw
      [Tile.Construction.Passes.Out.OutgoingFrames.rot_mod v s]

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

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

open Tile.Construction.Invariant.RootOwnership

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

end Actual

/-- A non-DELAY leg's actual run kind is non-DELAY. -/
theorem at_not_delay {n : Nat} {ρ : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {frame : NativeFrame} (h : At n ρ bay s idx i ctx frame)
    (hd : ∀ j, segAt bay idx ≠ .dly j) : ∀ run, ctx.kind ≠ .delay run := by
  intro run hrun
  have hcl := h.2.2.2.2
  cases hseg : segAt bay idx with
  | dly j => exact hd j hseg
  | out => rw [hseg] at hcl; rw [hcl.2.2.1] at hrun; cases hrun
  | lift =>
    rw [hseg] at hcl
    rcases hcl.2 with ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ <;>
      rw [hp] at hrun <;> cases hrun
  | trv j => rw [hseg] at hcl; obtain ⟨-,-,⟨p,hp⟩,-⟩ := hcl; rw [hp] at hrun; cases hrun
  | tdm j => rw [hseg] at hcl; obtain ⟨-,h3,p,hp,-⟩ := hcl; rw [hp] at hrun; cases hrun
  | tdn => rw [hseg] at hcl; obtain ⟨-,h3,p,hp,-⟩ := hcl; rw [hp] at hrun; cases hrun

/-- Only non-DELAY legs can leave the sender cube. The actual frame, pass,
word and control clause are retained from `O_at`. -/
theorem o_std_or_home {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x) :
    Tile.Construction.Progress.FiniteEnvelope.InCube code ρ.word.sender x.position ∨
    ∃ s idx i : Nat, ρ.frame.turn.val = s % 4 ∧
      At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
      (∀ j, segAt bay idx ≠ .dly j) ∧
      x.frame = fr code.tiles.length ρ bay s idx i ∧
      (legAt code.tiles.length bay idx).lo ≤ (i : Int) ∧
      (i : Int) ≤ (legAt code.tiles.length bay idx).hi := by
  obtain ⟨-,-,s,hs,idx,i,hAt⟩ := h
  have hidx := hAt.1
  have hlen := hAt.2.2.1
  have hcl := hAt.2.2.2.2
  have finish : (∀ j, segAt bay idx ≠ .dly j) →
      x.frame = fr code.tiles.length ρ bay s idx i →
      (i : Int) ≤ (legAt code.tiles.length bay idx).hi →
      ∃ s idx i : Nat, ρ.frame.turn.val = s % 4 ∧
        At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
        (∀ j, segAt bay idx ≠ .dly j) ∧
        x.frame = fr code.tiles.length ρ bay s idx i ∧
        (legAt code.tiles.length bay idx).lo ≤ (i : Int) ∧
        (i : Int) ≤ (legAt code.tiles.length bay idx).hi := by
    intro hd hfr hhi
    refine ⟨s,idx,i,hs,hAt,hd,hfr,?_,hhi⟩
    rw [legAt_lo _ bay hidx]
    exact Nat.cast_nonneg _
  cases hseg : segAt bay idx with
  | out =>
    right
    rw [hseg] at hcl
    obtain ⟨rfl,hfr,-,-⟩ := hcl
    obtain ⟨-,hhi,-⟩ := out_leg code.tiles.length bay hidx hseg
    exact finish (not_dly_out hseg) hfr (by rw [hhi]; rfl)
  | lift =>
    right
    rw [hseg] at hcl
    obtain ⟨hfr,hcases⟩ := hcl
    obtain ⟨-,hhi,-⟩ := lift_leg code.tiles.length bay hidx hseg
    apply finish (not_dly_lift hseg) hfr
    rw [hhi]
    rcases hcases with ⟨rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> norm_num
  | trv j =>
    right
    rw [hseg] at hcl
    obtain ⟨hfr,hi,-,-⟩ := hcl
    obtain ⟨-,hhi,-⟩ := trv_leg code.tiles.length bay hidx hseg
    exact finish (not_dly_trv hseg) hfr (by rw [hhi]; exact_mod_cast hi)
  | tdm j =>
    right
    rw [hseg] at hcl
    obtain ⟨hfr,hi,-⟩ := hcl
    obtain ⟨hhi,-⟩ := tdm_leg code.tiles.length bay hidx hseg
    exact finish (not_dly_tdm hseg) hfr (by rw [hhi]; omega)
  | tdn =>
    right
    rw [hseg] at hcl
    obtain ⟨hfr,hi,-⟩ := hcl
    obtain ⟨-,hhi,-⟩ := tdn_leg code.tiles.length bay hidx hseg
    exact finish (fun j hj => by rw [hseg] at hj; cases hj) hfr (by rw [hhi]; omega)
  | dly j =>
    left
    rw [hseg] at hcl
    obtain ⟨run,hctx,hfr,hF,hg,-,hw,hG⟩ := hcl
    obtain ⟨-,hdz,hmem⟩ := dly_leg code.tiles.length bay hidx hseg
    have hk : x.source.context.kind = .delay run := by rw [hctx]
    have hrl : run.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
        code.tiles.length := by rw [← hlen,hctx]
    have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5
        code.tiles.length := by
      rw [← hrl]
      exact (Tile.Construction.Passes.Delay.Word.stageRow_length _ _).symm
    have hbox := Tile.Construction.Passes.Delay.Cube.delay_moves_box x.source run hk
      (by rw [hrl]; have := two_le_L code.tiles.length; omega) x.frame.turn
      (List.getElem_mem x.index.isLt)
    rw [hrl] at hbox
    have hF0 : run.entryFrame = Tile.Construction.Passes.Out.OutgoingFrames.legFrame
        code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
            (legAt code.tiles.length bay idx) 0 := by
      rw [hF]
      unfold fr
      simp
    have hframe := Tile.Construction.Passes.Out.OutgoingFrames.delay_frame code.tiles.length run hF0
        hdz
    have hGd : (run.generation : Int) ≤ Tile.Construction.Chain.Footprint.dlyLast
        code.tiles.length := by
      have he := Tile.Construction.Chain.DelayBox.lastPass_eq_dlyLast (w := run.original.bits)
          code.tiles.length holen
      have hg' : (run.generation : Int) ≤ (Tile.Construction.Passes.Delay.Generation.lastGeneration
          run.original.bits : Int) := by
        exact_mod_cast hG
      exact hg'.trans (le_of_eq he)
    change Blocks.blockIndex _ (x.frame.place x.localMove.1) = _
    rw [hfr,hframe,Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place]
    apply Tile.Construction.Passes.Delay.Cube.delay_leg_cube code.tiles.length _ s hmem
        (Nat.cast_nonneg _)
    · unfold Tile.Construction.Chain.Footprint.dlyLast at hGd
      have : (2 : Int) ≤ Tile.Construction.Chain.RetentionHome.Lz code.tiles.length := by
        unfold Tile.Construction.Chain.RetentionHome.Lz
        exact_mod_cast two_le_L code.tiles.length
      omega
    · exact hbox

/-- The exact five crossing windows for any outgoing occurrence outside its owner.
This is a source-indexed geometric witness, not an asserted payload identity. -/
theorem o_cross_window_proof {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hout : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) :
    ∃ (s idx i : Nat) (site : Tile.Construction.Chain.RetentionHome.Site), ρ.frame.turn.val = s %
        4 ∧
      At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
      Tile.Construction.Chain.CrossSplit.siteLeg code.tiles.length site =
          chainLegAt code.tiles.length bay idx ∧
      (Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).lo ≤ (i : Int) ∧
      (i : Int) ≤ (Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).hi ∧
      Tile.Construction.Chain.Footprint.stdBox code.tiles.length
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1) ∧
      x.position = Tile.Construction.Chain.RetentionHome.place code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
        ((Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).place (i : Int)
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) := by
  rcases o_std_or_home h with home | ⟨s,idx,i,hs,hAt,hd,hfr,hlo,hhi⟩
  · exact (hout home).elim
  have hm : x.localMove ∈ x.source.moves x.frame.turn := List.getElem_mem _
  have hbox := std_piece_box x.source (at_not_delay hAt hd)
    (by rw [hAt.2.2.1]; have := two_le_L code.tiles.length; omega) x.frame.turn hm
  rw [hAt.2.2.1] at hbox
  have hpos : x.position = Tile.Construction.Chain.RetentionHome.place code.tiles.length
      (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
      ((legAt code.tiles.length bay idx).place (i : Int)
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) := by
    change x.frame.place x.localMove.1 = _
    rw [hfr]
    unfold fr
    exact Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place _ _ _ _ _ _
  have hk := kind_std code.tiles.length bay hAt.1 hd
  rcases Tile.Construction.Chain.CrossSplit.chain_split code.tiles.length
      ⟨s % 4,Nat.mod_lt _ (by norm_num)⟩
    (chainLegAt_mem code.tiles.length bay hAt.1) hlo hhi (by rw [hk]; exact hbox) with
    home | ⟨site,hsite,hl,hh⟩
  · apply (hout ?_).elim
    rw [hpos,place_mod,Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at _ _ home
  · refine ⟨s,idx,i,site,hs,hAt,hsite,hl,hh,hbox,?_⟩
    rw [hpos,← Tile.Construction.Chain.CrossSplit.siteLeg_place, hsite]
    rfl

section ActualEdge

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

end ActualEdge

end

end Tile.Construction.Labels.ForeignIntakeGeometry




end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Labels in
open Tile.Construction.Labels.ForeignIntakeGeometry in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Invariant.RootOwnership in
open Tile.Construction.Passes.Out.OutgoingEnvelope in
open Tile.Construction.Passes.Out.OutgoingLegs in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hout : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender),
    ∃ (s idx i : Nat) (site : Tile.Construction.Chain.RetentionHome.Site), ρ.frame.turn.val = s %
        4 ∧
      At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
      Tile.Construction.Chain.CrossSplit.siteLeg code.tiles.length site =
          chainLegAt code.tiles.length bay idx ∧
      (Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).lo ≤ (i : Int) ∧
      (i : Int) ≤ (Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).hi ∧
      Tile.Construction.Chain.Footprint.stdBox code.tiles.length
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1) ∧
      x.position = Tile.Construction.Chain.RetentionHome.place code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
        ((Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).place (i : Int)
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) :=
  @Tile.Construction.Labels.ForeignIntakeGeometry.o_cross_window_proof
end
