-- Prove2me | solution 1 for Tile.Construction.Return.EntryRecipeCover.entryRecipeCover
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:03:28.118947+00:00
-- url     : https://prove2.me/submissions/8b846eef-3365-4681-8b9e-0028efcec80b

import Definitions.hex_79.hex_20.Def_Tile_Construction_Passes_Fup_SeamTables
import Definitions.hex_44.hex_d8.Def_Tile_Construction_Probe_TailSim
import Definitions.hex_6e.hex_7e.Def_Tile_Construction_Passes_Lift_Lift1StationShear
import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
import Definitions.hex_4f.hex_81.Def_Tile_Construction_Probe_RowChain
import Definitions.hex_ae.hex_d1.Def_Tile_Construction_Probe_RowChainData
import Theorems.hex_96.hex_5d.Thm_Tile_Construction_Reset_EntryCover_reset_point
import Theorems.hex_b6.hex_95.Thm_Tile_Construction_Probe_EntryCover_probe_zero_point
import Definitions.hex_ce.hex_26.Def_Tile_Construction_Native_ProbeTailLawU
import Theorems.hex_29.hex_d6.Thm_Tile_Construction_Return_RetEntryCover_ret_entry_cover
import Theorems.hex_46.hex_48.Thm_Tile_Construction_Prefix_EntryRecipeCover_q6_family_cover
import Theorems.hex_4f.hex_45.Thm_Tile_Construction_Select_EntryRecipeCover_select_family_cover
import Theorems.hex_45.hex_dc.Thm_Tile_Construction_Chain_EntryCover_chain_entry_cover
import Theorems.hex_d5.hex_f7.Thm_Tile_Construction_Select_PhaseZeroEntryRecipeCover_phaseZero_family_cover
import Theorems.hex_fe.hex_eb.Thm_Tile_Construction_Return_CdEntryCover_cd_entry_cover
import Theorems.hex_b1.hex_b5.Thm_Tile_Construction_Passes_Out_OutgoingEntryCover_outgoing_entry_cover
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Chain
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Tactic.DeriveFintype
import Aesop.Search.Queue
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.Nat.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Data.List.Zip
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.BasicAux
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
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
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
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
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Ext
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Cast.Defs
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
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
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
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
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
import Mathlib.Tactic.NormNum.Result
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
import Init.Data.Option.Lemmas
import Init.Data.Nat.ToString
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth
import Lean.Elab.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Position
section

namespace Tile

namespace Geometry

/-- Successive translations add their displacement vectors. -/
theorem Position.translate_translate {d : ℕ} (u v p : Position d) :
    Position.translate u (Position.translate v p) =
      Position.translate (u + v) p := by
  ext i
  exact (add_assoc (u i) (v i) (p i)).symm

end Geometry

end Tile



end

-- source: Tile.Geometry.Shear
section

set_option autoImplicit false

namespace Tile.Geometry.Shear

open Tile.Geometry.Segments

theorem sp_mem_shearGo : ∀ (rest : List Pt) (prev sp : Pt), sp ∈ shearGo prev sp rest
  | [], _, _ => by simp [shearGo]
  | cur :: rest, prev, sp => by
    unfold shearGo
    split_ifs <;> simp

theorem mem_shearGo : ∀ (rest : List Pt) (prev sp q : Pt), q ∈ rest →
    shP q ∈ shearGo prev sp rest
  | [], _, _, _, h => by simp at h
  | cur :: rest, prev, sp, q, h => by
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      have := sp_mem_shearGo rest cur (shP cur)
      unfold shearGo
      split_ifs <;> simp [this]
    · have := mem_shearGo rest cur (shP cur) q h
      unfold shearGo
      split_ifs <;> simp [this]

/-- **Every cell of a path, shifted, is a cell of its shear.** -/
theorem mem_shear {L : List Pt} {q : Pt} (h : q ∈ L) : shP q ∈ shear L := by
  cases L with
  | nil => simp at h
  | cons a rest =>
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      exact sp_mem_shearGo rest a (shP a)
    · exact mem_shearGo rest a (shP a) q h

end Tile.Geometry.Shear



end

-- source: Tile.Construction.Probe.Word
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

theorem prun_append (s : PState) (u v : List Bool) :
    prun s (u ++ v) = ((prun s u).1 ++ (prun (prun s u).2 v).1, (prun (prun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, prun, ih]

theorem digit_step : ∀ c seen v : Bool, (c = true ∨ seen = true) →
    prun (pP c seen) (bitSym v) = (bitSym (xor v c), pP (c && !v) true) := by
  decide +kernel

theorem head_step :
    prun pInitial ([true] ++ sepSym false) = ([true] ++ sepSym false, pP true false) := by
  decide +kernel

theorem close_step : ∀ c : Bool,
    prun (pP c true) (sepSym false ++ endSym) = (sepSym false ++ endSym, pDone c) := by
  decide +kernel

theorem key_done : pkey (pDone false) = .cont ∧ pkey (pDone true) = .term := by
  decide

theorem digits_run : ∀ (ds : List Bool) (c seen : Bool), (c = true ∨ seen = true) →
    prun (pP c seen) (ds.flatMap bitSym) =
      ((decr c ds).1.flatMap bitSym, pP (decr c ds).2 (seen || !ds.isEmpty)) := by
  intro ds
  induction ds with
  | nil => intro c seen _; simp [prun, decr]
  | cons v ds ih =>
      intro c seen h
      rw [List.flatMap_cons, prun_append, digit_step c seen v h]
      simp only
      rw [ih (c && !v) true (Or.inr rfl)]
      simp [decr]

/-- **One PROBE6 pass on the word layer.**  On the probe word with a nonempty
value field `ds`, the driver writes the probe word of the decremented field and
ends in `pDone` of the final borrow. -/
theorem probe_pass_word (ds : List Bool) (hds : ds ≠ []) :
    prun pInitial (probeWord ds) = (probeWord (decr true ds).1, pDone (decr true ds).2) := by
  have hw : probeWord ds =
      ([true] ++ sepSym false) ++ (ds.flatMap bitSym ++ (sepSym false ++ endSym)) := by
    simp [probeWord]
  have hw' : probeWord (decr true ds).1 =
      ([true] ++ sepSym false) ++ ((decr true ds).1.flatMap bitSym ++
          (sepSym false ++ endSym)) := by
    simp [probeWord]
  rw [hw, hw', prun_append, head_step]
  simp only
  rw [prun_append, digits_run ds true false (Or.inl rfl)]
  simp only
  have hne : (false || !ds.isEmpty) = true := by
    cases ds with
    | nil => exact absurd rfl hds
    | cons _ _ => rfl
  rw [hne, close_step]

theorem decr_length : ∀ (c : Bool) (ds : List Bool), (decr c ds).1.length = ds.length := by
  intro c ds
  induction ds generalizing c with
  | nil => rfl
  | cons v ds ih => simp [decr, ih]

/-- The decrement with borrow: `val` of the written field plus the borrow-out
times `2 ^ width` equals `val` of the read field minus the borrow-in, plus
`2 ^ width` when it wraps. -/
theorem decr_val : ∀ (c : Bool) (ds : List Bool),
    val (decr c ds).1 + (if c then 1 else 0) =
      val ds + (if (decr c ds).2 then 2 ^ ds.length else 0) := by
  intro c ds
  induction ds generalizing c with
  | nil => cases c <;> simp [decr, val]
  | cons v ds ih =>
      have h := ih (c && !v)
      simp only [decr, val, List.length_cons, pow_succ]
      cases hB : (decr (c && !v) ds).2 <;> simp only [hB] at h ⊢ <;>
        cases c <;> cases v <;> (try simp at h ⊢) <;> omega

/-- A nonzero field is decremented without wrap (key `continue`); the zero
field wraps (key `terminal`). -/
theorem decr_true (ds : List Bool) :
    val (decr true ds).1 + 1 = val ds + (if (decr true ds).2 then 2 ^ ds.length else 0) :=
  by simpa using decr_val true ds

theorem val_lt (ds : List Bool) : val ds < 2 ^ ds.length := by
  induction ds with
  | nil => simp [val]
  | cons v ds ih => cases v <;> simp [val, pow_succ] <;> omega

theorem borrow_iff_zero (ds : List Bool) : (decr true ds).2 = true ↔ val ds = 0 := by
  have h := decr_true ds
  have hl := val_lt (decr true ds).1
  rw [decr_length] at hl
  constructor
  · intro hb; rw [hb] at h; simp at h; omega
  · intro hz
    by_contra hb
    simp only [Bool.not_eq_true] at hb
    rw [hb] at h; simp at h; omega

theorem rowWord_length (ds : List Bool) : ∀ k, (rowWord ds k).length = ds.length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [rowWord, decr_length, ih]

theorem rowWord_val (ds : List Bool) : ∀ k, k ≤ val ds → val (rowWord ds k) = val ds - k := by
  intro k
  induction k with
  | zero => intro _; simp [rowWord]
  | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hne : val (rowWord ds k) ≠ 0 := by omega
      have hb : (decr true (rowWord ds k)).2 = false := by
        cases hbb : (decr true (rowWord ds k)).2
        · rfl
        · exact absurd ((borrow_iff_zero _).1 hbb) hne
      have h := decr_true (rowWord ds k)
      rw [hb] at h
      simp only [rowWord]
      simp at h
      omega

/-- **The probe makes exactly `val ds` continue passes and then one terminal
pass.**  Pass `k` (reading `rowWord ds k`) ends with key `continue` for
`k < val ds` and with key `terminal` for `k = val ds`. -/
theorem probe_rows (ds : List Bool) (hds : ds ≠ []) (k : Nat) (hk : k ≤ val ds) :
    (prun pInitial (probeWord (rowWord ds k))).1 = probeWord (rowWord ds (k + 1)) ∧
    pkey (prun pInitial (probeWord (rowWord ds k))).2 = (if k < val ds then .cont else .term) := by
  have hne : rowWord ds k ≠ [] := by
    intro h
    have := rowWord_length ds k
    rw [h] at this
    exact hds (List.length_eq_zero_iff.mp this.symm)
  rw [probe_pass_word _ hne]
  refine ⟨rfl, ?_⟩
  have hv := rowWord_val ds k hk
  by_cases hlt : k < val ds
  · rw [if_pos hlt]
    have hb : (decr true (rowWord ds k)).2 = false := by
      cases hbb : (decr true (rowWord ds k)).2
      · rfl
      · have := (borrow_iff_zero _).1 hbb; omega
    simp only [hb, key_done.1]
  · rw [if_neg hlt]
    have hb : (decr true (rowWord ds k)).2 = true := (borrow_iff_zero _).2 (by omega)
    simp only [hb, key_done.2]

end Tile.Construction.Probe.Word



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

namespace Move

@[simp] theorem toPlacement_position (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) :
    (toPlacement S move).position = move.1 := rfl

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem translate_zero (p : Position d) : Position.translate 0 p = p := by
  funext i
  simp [Position.translate]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

theorem stations_length_lt (s : D.State) (w : List Bool) :
    ∀ t ∈ D.stations s w, t.2.2.length < w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
      intro t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · have := ih (D.step s b) t ht
        simp only [List.length_cons]
        omega

@[simp] theorem lastStation_nil (s : D.State) (b : Bool) : D.lastStation s b [] = (s, b) := rfl

/-- Every placement of a row is a template entry of one of its stations at
that station's origin. -/
theorem mem_passSchedule (S : System d Label) (s : D.State) (w : List Bool)
    (pl : S.Placement) :
    pl ∈ D.passSchedule S s w ↔
      ∃ t ∈ D.stations s w, ∃ q ∈ D.template t.1 t.2.1,
        pl = Move.toPlacement S (translateMove (D.origin t.2.2.length) q) := by
  induction w generalizing s with
  | nil => simp [passSchedule]
  | cons b w ih =>
      rw [passSchedule_cons, List.mem_append, ih, stations_cons]
      constructor
      · rintro (h | ⟨t, ht, q, hq, rfl⟩)
        · simp only [stationSchedule, placed, List.mem_map] at h
          obtain ⟨m, ⟨q, hq, rfl⟩, rfl⟩ := h
          exact ⟨(s, b, w), List.mem_cons_self, q, hq, rfl⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, q, hq, rfl⟩
      · rintro ⟨t, ht, q, hq, rfl⟩
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · left
          simp only [stationSchedule, placed, List.mem_map]
          exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · right
          exact ⟨t, ht, q, hq, rfl⟩

end Driver

end Tile.Construction.Passes.Driver



end

-- source: Tile.Construction.Passes.Declared
section

set_option autoImplicit false

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace Tile.Construction.Passes.Declared

theorem mem_listUnion {α β : Type*} [DecidableEq β] {l : List α} {f : α → Finset β}
    {x : β} : x ∈ listUnion l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [listUnion]
  | cons a l ih =>
      change x ∈ f a ∪ listUnion l f ↔ _
      rw [Finset.mem_union, ih]
      simp

end Tile.Construction.Passes.Declared

open Tile.Construction.Passes.Declared

namespace Tile.Construction.Passes.Driver.Driver

variable {d : ℕ} {Label : Type*} [DecidableEq Label] (D : Driver d Label)

end Tile.Construction.Passes.Driver.Driver

namespace Tile.Construction.Passes.Choice

variable {d : ℕ} {Label : Type} [DecidableEq Label]

section DeclRunPass

variable {S : System d Label}

end DeclRunPass

end Tile.Construction.Passes.Choice



end

-- source: Tile.Construction.Prefix.ProbeTailCellSim
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailCellSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

variable {d : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- `listUnion` over a mapped list. -/
theorem listUnion_map {α α' β : Type*} [DecidableEq β] (l : List α) (g : α → α')
    (f : α' → Finset β) : listUnion (l.map g) f = listUnion l (f ∘ g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [listUnion, List.map_cons, List.foldr_cons] at ih ⊢
      rw [ih]
      rfl

namespace DriverCellSim

variable {N : Driver d A} {S : Driver d B} (C : DriverCellSim N S)

include C

/-- Station origins agree (equal pitch). -/
theorem origin_eq (k : ℕ) : S.origin k = N.origin k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Driver.origin_succ, Driver.origin_succ, ih, C.shift]

/-- The cells of a placed station agree. -/
theorem placed_pos (q : N.State) (b : Bool) (k : ℕ) :
    (S.placed (C.state q) b k).map Prod.fst = (N.placed q b k).map Prod.fst := by
  have h := C.template_pos q b
  simp only [Driver.placed, List.map_map, Function.comp_def, translateMove] at h ⊢
  rw [C.origin_eq k]
  have h' := congrArg (List.map (Position.translate (N.origin k))) h
  simpa only [List.map_map, Function.comp_def] using h'

/-- **The pass schedules have the same positions**, station by station. -/
theorem passSchedule_positions (SS : System d B) (SN : System d A) (q : N.State)
    (w : List Bool) :
    (S.passSchedule SS (C.state q) w).map (·.position) =
      (N.passSchedule SN q w).map (·.position) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
      rw [Driver.passSchedule_cons, Driver.passSchedule_cons, List.map_append,
        List.map_append, ← C.step q b, ih (N.step q b)]
      congr 1
      have h := C.placed_pos q b w.length
      simpa only [Driver.stationSchedule, List.map_map, Function.comp_def,
        Move.toPlacement_position] using h

/-- The stations of the simulating pass are the mapped stations. -/
theorem stations_eq (q : N.State) (w : List Bool) :
    S.stations (C.state q) w =
      (N.stations q w).map (fun t => (C.state t.1, t.2.1, t.2.2)) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
      rw [Driver.stations_cons, Driver.stations_cons, List.map_cons, ← C.step q b,
        ih (N.step q b)]

/-- The declared occupied needs of a row agree. -/
theorem cutOccupied_eq (q : N.State) (b : Bool) (w : List Bool) :
    S.cutOccupied (C.state q) b w = N.cutOccupied q b w := by
  unfold Driver.cutOccupied
  rw [C.stations_eq, listUnion_map, C.parent, C.origin_eq]
  congr 1
  unfold listUnion
  apply congrArg (fun f => List.foldr f ∅ (N.stations q (b :: w)))
  funext t s
  simp only [Function.comp_def, C.carried, C.origin_eq]

end DriverCellSim

end Tile.Construction.Prefix.ProbeTailCellSim



end

-- source: Tile.Construction.Passes.Delay.PrefixAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry

/-- A finite indexed line ends at its final index. -/
theorem indexed_last (f : Nat → Pt) (n : Nat) :
    (f 0 :: (List.range n).map (fun i => f (i+1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i+1)) =
      (List.range (n+1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

/-- Signed interpolation traverses the entire endpoint difference. -/
theorem step_endpoint (a b : Int) :
    a + (if 0 < b-a then 1 else -1) * ((b-a).natAbs : Int) = b := by
  by_cases hp : 0 < b-a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg,
      Int.natAbs_of_nonneg (by omega)]
    omega

/-- Unlike arbitrary corner pairs, aligned corners interpolate to their
stated destination; this is the seam condition for polyline composition. -/
theorem axisSegment_last (a b : Pt) (ha : Aligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold Aligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
    have h := indexed_last
      (fun i => (a.1+(if 0 < b.1-a.1 then 1 else -1)*(i:Int),a.2.1,a.2.2))
      (b.1-a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
      have h := indexed_last
        (fun i => (a.1,a.2.1+(if 0 < b.2.1-a.2.1 then 1 else -1)*(i:Int),a.2.2))
        (b.2.1-a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := indexed_last
        (fun i => (a.1,a.2.1,a.2.2+(if 0 < b.2.2-a.2.2 then 1 else -1)*(i:Int)))
        (b.2.2-a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

end Tile.Construction.Passes.Delay.PrefixAdjacency



end

-- source: Tile.Construction.Passes.Lift.PolylineShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PolylineShear

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment Pt)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned)

theorem isChain_of_alignedB : ∀ xs : List Pt, alignedB xs = true → List.IsChain Aligned xs
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    simp only [alignedB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.IsChain.cons_cons h.1 (isChain_of_alignedB (b :: rest) h.2)

end Tile.Construction.Passes.Lift.PolylineShear



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt)

open Tile.Geometry.Segments (pieceBoxes Covers InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Lift.PolylineShear (isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

/-- **Annotating keeps the cells.** -/
theorem annotateR_cells : ∀ (pr : Pt) (L : List MoveR), (annotateR pr L).map EntR.c = L.map cellR
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotateR, List.map_cons, cellR, annotateR_cells (P3 m.1) rest]

theorem bridgeMovesR_cells (a b : MoveR) (g : LR) (up : Bool) :
    (bridgeMovesR a b g up).map cellR = Tile.Geometry.Shear.bridge (cellR a) (cellR b) up := by
  simp only [bridgeMovesR, Tile.Geometry.Shear.bridge, List.map_map]
  rfl

/-- **The shear commutes with the cells.** -/
theorem shearGoR_cells : ∀ (L : List MoveR) (prev sprev : MoveR),
    (shearGoR prev sprev L).map cellR =
      Tile.Geometry.Shear.shearGo (cellR prev) (cellR sprev) (L.map cellR)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpR prev cur = Tile.Geometry.Shear.crossUp (cellR prev) (cellR cur) := rfl
    have hd : crossesDownR prev cur = Tile.Geometry.Shear.crossDown (cellR prev) (cellR cur) :=
      rfl
    have hs : cellR (shiftedR cur) = Tile.Geometry.Shear.shP (cellR cur) := rfl
    have hbb : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (beforeBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (afterBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have ih := shearGoR_cells rest
    simp only [shearGoR, Tile.Geometry.Shear.shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesR_cells, hbb, hab, hs, ih]

theorem shearMovesR_cells (L : List MoveR) :
    (shearMovesR L).map cellR = shear (L.map cellR) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesR, shear, List.map_cons]
    exact shearGoR_cells rest a (shiftedR a)

/-- The cells of a serial piece are its points. -/
theorem serialPieceR_cells (xs : List Pt) (producer : Pt) (incoming : LR) (edge : ℕ → LR)
    (finalPort : Option (Direction 3 × LR)) :
    (serialPieceR xs producer incoming edge finalPort).map cellR = xs := by
  have h : (serialPieceR xs producer incoming edge finalPort).map cellR =
      (List.finRange xs.length).map xs.get := by
    simp only [serialPieceR, List.map_map]
    rfl
  rw [h]
  first
    | exact List.finRange_map_get xs
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp)

theorem eLo_cells (first : Bool) :
    (eLo first).map EntR.c = shear (lowerPoints 31 0 first) := by
  rw [eLo, annotateR_cells, LoR, shearMovesR_cells, lowerPieceR, serialPieceR_cells]

theorem eH_cells : eH.map EntR.c = shear (headPoints (-1) 0) := by
  rw [eH, annotateR_cells, HR, shearMovesR_cells, headPieceR, serialPieceR_cells]

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Lift.Lift1StationShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1StationShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Geometry.Segments (Covers InBox pieceBoxes inBox_self)

open Tile.Geometry.Shear

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt MoveL LL P3 Ent annotate ents stationL stationPieceL nativeStationPieceL readerPieceL nativeStorePieceL rawStorePieceL nativeReturnPieceL nativeReturnPathL loPieceL guidePieceL forkTileL storeBridgeL returnBridgeL shearMovesL shearGoL shiftedL crossesUpL crossesDownL crossedGlueL beforeBridgeL afterBridgeL bridgeMovesL)

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown)

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint)

theorem annotate_cells : ∀ (pr : Pt) (l : List MoveL), (annotate pr l).map Ent.c = l.map cellL
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotate, List.map_cons, cellL, annotate_cells (P3 m.1) rest]

theorem bridgeMovesL_cells (a b : MoveL) (g : LL) (up : Bool) :
    (bridgeMovesL a b g up).map cellL = bridge (cellL a) (cellL b) up := by
  simp only [bridgeMovesL, bridge, List.map_map]
  rfl

theorem shearGoL_cells : ∀ (L : List MoveL) (prev sprev : MoveL),
    (shearGoL prev sprev L).map cellL = shearGo (cellL prev) (cellL sprev) (L.map cellL)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpL prev cur = crossUp (cellL prev) (cellL cur) := rfl
    have hd : crossesDownL prev cur = crossDown (cellL prev) (cellL cur) := rfl
    have hs : cellL (shiftedL cur) = shP (cellL cur) := rfl
    have hbb : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (beforeBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (afterBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have ih := shearGoL_cells rest
    simp only [shearGoL, shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesL_cells, hbb, hab, hs, ih]

theorem shearMovesL_cells (L : List MoveL) : (shearMovesL L).map cellL = shear (L.map cellL) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesL, shear, List.map_cons]
    exact shearGoL_cells rest a (shiftedL a)

/-- **The station cells are the shear of the unsheared station cells.** -/
theorem ents_shear (p : Parity) (b w : Bool) :
    (ents p b w).map Ent.c = shear ((stationPieceL p b w).map cellL) := by
  rw [Tile.Construction.Passes.Lift.Lift1J.ents, annotate_cells,
      Tile.Construction.Passes.Lift.Lift1J.stationL, shearMovesL_cells]

theorem reader_cells (b : Bool) : (readerPieceL b).map cellL = readerC b := by
  cases b <;> rfl

theorem rawStore_cells (p : Parity) (b w : Bool) :
    (rawStorePieceL p b w).map cellL = startC p b ++ runC p b w ++ termC p w := by
  cases p <;> simp only [rawStorePieceL, startC, runC, termC, List.map_append, List.map_map] <;> rfl

theorem map_flatMap' {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_append, map_flatMap' f g l]

theorem store_cells (p : Parity) (b w : Bool) :
    (nativeStorePieceL p b w).map cellL = storeC p b w := by
  rw [nativeStorePieceL, map_flatMap', storeC]
  congr 1
  funext m
  dsimp only
  unfold preS
  split_ifs <;> rfl

theorem return_cells (p : Parity) (w : Bool) : (nativeReturnPathL p w).map cellL = retC p w := by
  rw [nativeReturnPathL, map_flatMap', retC]
  congr 1
  funext i
  dsimp only
  unfold postR
  cases crossesDown p w i <;> rfl

theorem lo_cells (p : Parity) : (loPieceL p).map cellL = loC p := by
  cases p <;> rfl

theorem guide_cells : guidePieceL.map cellL = guideC := by
  simp only [guidePieceL, guideC, List.map_map]
  rfl

/-- **The unsheared station cells, piece by piece.** -/
theorem cells_eq (p : Parity) (b w : Bool) :
    (stationPieceL p b w).map cellL =
      readerC b ++ storeC p b w ++ (retC p w ++ loC p) ++ guideC ++ [(31, 1, 0)] := by
  rw [stationPieceL, nativeStationPieceL, Tile.Construction.Passes.Lift.Lift1J.nativeReturnPieceL]
  simp only [List.map_append, reader_cells, store_cells, return_cells, lo_cells, guide_cells,
    List.map_cons, List.map_nil]
  rfl

end Tile.Construction.Passes.Lift.Lift1StationShear



end

-- source: Tile.Construction.Passes.Fup.Cells
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Cells

open Tile.Construction.Passes.Lift.Lift1J (Pt P3)

open Tile.Geometry.Segments (Covers InReg BoxIn InBox region_of_covers)

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR cellR annotateR_cells TR LoR WR HR eT eLo eW eH boxT boxLo boxW boxH)

open Tile.Geometry.Shear (shP shear shearGo mem_shear sp_mem_shearGo)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned axisSegment_last)

open Tile.Construction.Passes.Lift.PolylineShear (isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (headCorners lowerCorners)

/-- **Every corner of an aligned polyline is one of its cells.** -/
theorem corner_mem_polyline : ∀ xs : List Pt, List.IsChain Aligned xs → ∀ c ∈ xs,
    c ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs
  | [], _, c, hc => by simp at hc
  | [a], _, c, hc => by
    change c ∈ [a]
    exact hc
  | a :: b :: rest, h, c, hc => by
    obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
    have hb : b ∈ a :: Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b :=
      List.mem_of_getLast? (axisSegment_last a b hab)
    have hpl : Tile.Construction.Passes.Fan.StructuralGuide.polyline (b :: rest) =
        b :: (Tile.Construction.Passes.Fan.StructuralGuide.polyline (b :: rest)).drop 1 := by
      cases rest <;> rfl
    change c ∈ (a :: Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) ++
      (Tile.Construction.Passes.Fan.StructuralGuide.polyline (b :: rest)).drop 1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_append_left _ (List.mem_cons.mpr (Or.inl rfl))
    · have ih := corner_mem_polyline (b :: rest) hr c hc
      rw [hpl] at ih
      rcases List.mem_cons.mp ih with rfl | ih
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ ih

/-- A corner of an aligned polyline, shifted, is a cell of the sheared polyline. -/
theorem shP_corner_mem {xs : List Pt} (h : List.IsChain Aligned xs) {c : Pt} (hc : c ∈ xs) :
    shP c ∈ shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline xs) :=
  mem_shear (corner_mem_polyline xs h c hc)

/-- The cells of the lower path: its sheared polyline. -/
theorem LoR_cells (first : Bool) :
    (LoR first).map cellR =
      shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline (lowerCorners 31 0 first)) := by
  rw [← annotateR_cells (31, 8, 5) (LoR first)]
  exact Tile.Construction.Passes.Lift.Lift1RouteJ.eLo_cells first

/-- The cells of the head: its sheared polyline. -/
theorem HR_cells :
    HR.map cellR = shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline
        (headCorners (-1) 0)) := by
  rw [← annotateR_cells (-1, 8, 5) HR]
  exact Tile.Construction.Passes.Lift.Lift1RouteJ.eH_cells

/-- A corner of the head, shifted, is a head cell. -/
theorem HR_corner {c : Pt} (hc : c ∈ headCorners (-1) 0) : shP c ∈ HR.map cellR := by
  rw [HR_cells]
  exact shP_corner_mem (isChain_of_alignedB (headCorners (-1) 0) (by decide)) hc

/-- A corner of the lower path, shifted, is a cell of the lower path. -/
theorem LoR_corner (first : Bool) {c : Pt} (hc : c ∈ lowerCorners 31 0 first) :
    shP c ∈ (LoR first).map cellR := by
  rw [LoR_cells]
  exact shP_corner_mem (isChain_of_alignedB (lowerCorners 31 0 first) (by cases first <;> decide))
    hc

/-- The head's corner `(-1,25,4)`, shifted to `(-1,25,11)`, is a head cell. -/
theorem HR_guard : ((-1 : ℤ), (25 : ℤ), (11 : ℤ)) ∈ HR.map cellR := by
  have h := HR_corner (c := ((-1 : ℤ), (25 : ℤ), (4 : ℤ))) (by decide)
  have e : shP ((-1 : ℤ), (25 : ℤ), (4 : ℤ)) = ((-1 : ℤ), (25 : ℤ), (11 : ℤ)) := by decide
  rwa [e] at h

/-- The lower path's marker corner `(31, y, z)` (`y, z = 18, 1` for the first segment, else
`19, 0`), shifted, is a cell of the lower path. -/
theorem LoR_marker (first : Bool) :
    shP (31, (if first then 18 else 19 : ℤ), (if first then 1 else 0 : ℤ)) ∈
      (LoR first).map cellR :=
  LoR_corner first (by cases first <;> decide)

open Tile.Construction.Passes.Lift.Lift1J (Parity MoveL ents stationL)

open Tile.Construction.Passes.Lift.Lift1StationShear (cellL annotate_cells stBoxes)

open Tile.Construction.Passes.Lift.Lift1StationShear (ents_shear cells_eq rawStore_cells storeC termC)

open Tile.Geometry.Shear (nsP)

/-- The station cells are the shear of the unsheared station cells. -/
theorem station_shear (p : Parity) (b w : Bool) :
    (stationL p b w).map cellL = shear ((Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b
        w).map cellL) := by
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w)]
  exact ents_shear p b w

/-- **The store's last cell** `(2, Y, 0)` (`Y` the store row), lifted north and sheared, is a
station cell. -/
theorem station_store_end (p : Parity) (b w : Bool) :
    shP (nsP (Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w)
      (2, Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w, 0)) ∈
          (stationL p b w).map cellL := by
  have h1 : ((2 : ℤ), Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w, (0 : ℤ)) ∈
      (Tile.Construction.Passes.Lift.Lift1J.rawStorePieceL p b w).map cellL := by
    rw [rawStore_cells]
    apply List.mem_append_right
    cases p <;> simp [termC]
  obtain ⟨m, hm, hmc⟩ := List.mem_map.mp h1
  have h2 : nsP (Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w)
      (2, Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w, 0) ∈ storeC p b w := by
    unfold storeC
    refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
    rw [hmc]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have h3 : nsP (Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w)
      (2, Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY w, 0) ∈
        (Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b w).map cellL := by
    rw [cells_eq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ h2)))
  rw [station_shear]
  exact mem_shear h3

open Tile.Geometry.Shear (crossDown crossUp Step)

open Tile.Construction.Passes.Lift.Lift1StationShear (readerC loC guideC retC startC runC preS)

end Tile.Construction.Passes.Fup.Cells



end

-- source: Tile.Construction.Passes.Fup.Tables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Tables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

theorem shiftEntries_zero : ∀ l : List Entry, shiftEntries 0 l = l
  | [] => rfl
  | e :: l => congrArg (e :: ·) (shiftEntries_zero l)

@[simp] theorem shiftEntry_cell (n : ℕ) (e : Entry) : (shiftEntry n e).cell = e.cell := (rfl)

@[simp] theorem shiftEntry_row (n : ℕ) (e : Entry) : (shiftEntry n e).row = e.row + n := (rfl)

theorem shiftEntries_eq_map (n : ℕ) (l : List Entry) :
    shiftEntries n l = l.map (shiftEntry n) := (rfl)

theorem mem_shiftEntries_of_mem (n : ℕ) {l : List Entry} {e : Entry} (h : e ∈ l) :
    shiftEntry n e ∈ shiftEntries n l := by
  rw [shiftEntries_eq_map]
  exact List.mem_map_of_mem h

/-- A cell witness transports along the row shift. -/
theorem exists_shiftEntries {n : ℕ} {l : List Entry} {P : Cell → Prop}
    (h : ∃ e ∈ l, P e.cell) : ∃ e ∈ shiftEntries n l, P e.cell := by
  obtain ⟨e, he, hp⟩ := h
  exact ⟨shiftEntry n e, mem_shiftEntries_of_mem n he, hp⟩

theorem stationTable_shift (j : Fin 9) (p b : Bool) :
    stationTable j p b = shiftEntries (876 * j.val) (stationTable 0 p b) := by
  obtain ⟨j, hj⟩ := j
  cases p <;> cases b <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

/-- Placing a typed move by `entOf 0` keeps its cell. -/
theorem cells_entOf0 {α : Type} (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab)
    (L : List (Position 3 × PhysicalTile 3 α)) :
    (L.map (Tile.Construction.Passes.Fup.TypedTables.entOf 0 g)).map Entry.cell =
      L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, Tile.Construction.Passes.Fup.TypedTables.entOf,
    Entry.cell, Tile.Construction.Passes.Lift.Lift1J.P3, Int.add_zero]

/-- **The pass-0 station cells are the station's cells.** -/
theorem stationTable_cells0 (p b : Bool) :
    (stationTable 0 p b).map Entry.cell =
      (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) b b).map
          Tile.Construction.Passes.Lift.Lift1StationShear.cellL := by
  cases p <;> cases b
  all_goals exact cells_entOf0 _ _

end Tile.Construction.Passes.Fup.Tables



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

theorem resetLowerFirst_points (p : Parity) :
    (resetLowerFirst p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) := by
  cases p <;> rfl

theorem resetLowerMid_points (p : Parity) :
    (resetLowerMid p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) := by
  cases p <;> rfl

theorem resetWest_points (p : Parity) :
    (resetWest p).map resetEntryPt = (Tile.Construction.Prefix.Stitch.points .west).map
        (resetShift 31) := by
  cases p <;> rfl

theorem resetMfork_points (p : Parity) : (resetMfork p).map resetEntryPt = [(-1, 8, 5)] := by
  cases p <;> rfl

theorem resetHead_points (p : Parity) :
    (resetHead p).map resetEntryPt =
      (Tile.Construction.Prefix.ProbeResetLN.points .head).map (resetShift (-1)) := by
  cases p <;> rfl

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Passes.Fup.RouteTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

theorem segEastRaw_shift (j : Fin 9) (p : Bool) :
    segEastRaw j p = shiftEntries (876 * j.val) (segEastRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem segWestRaw_shift (j : Fin 9) (p : Bool) :
    segWestRaw j p = shiftEntries (876 * j.val) (segWestRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem headRaw_shift (j : Fin 9) (p : Bool) :
    headRaw j p = shiftEntries (876 * j.val) (headRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem shiftEntries_map_shiftX (n : ℕ) (dx : ℤ) (l : List Entry) :
    (shiftEntries n l).map (shiftX dx) = shiftEntries n (l.map (shiftX dx)) := by
  rw [shiftEntries_eq_map, shiftEntries_eq_map, List.map_map, List.map_map]
  rfl

theorem segTable_shift (j : Fin 9) (p east : Bool) :
    segTable j p east = shiftEntries (876 * j.val) (segTable 0 p east) := by
  cases east
  · show (segWestRaw j p).map (shiftX 31) = shiftEntries _ ((segWestRaw 0 p).map (shiftX 31))
    rw [segWestRaw_shift j p, shiftEntries_map_shiftX]
  · show (segEastRaw j p).map (shiftX 31) = shiftEntries _ ((segEastRaw 0 p).map (shiftX 31))
    rw [segEastRaw_shift j p, shiftEntries_map_shiftX]

theorem headTable_shift (j : Fin 9) (p : Bool) :
    headTable j p = shiftEntries (876 * j.val) (headTable 0 p) := by
  unfold headTable
  rw [headRaw_shift j p, shiftEntries_map_shiftX]

/-- Placing a typed move by `entOf dx` and shifting back by `-dx` keeps its cell. -/
theorem cell_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (m) :
    Entry.cell (shiftX sx (Tile.Construction.Passes.Fup.TypedTables.entOf dx g m)) =
      Tile.Construction.Passes.Lift.Lift1J.P3 m.1 := by
  simp only [Tile.Construction.Passes.Fup.TypedTables.entOf, shiftX, Entry.cell,
    Tile.Construction.Passes.Lift.Lift1J.P3]
  congr 1
  omega

/-- The cells of a list of placed and shifted-back typed moves. -/
theorem cells_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (L : List _) :
    ((L.map (Tile.Construction.Passes.Fup.TypedTables.entOf dx g)).map (shiftX sx)).map
      Entry.cell = L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  exact List.map_congr_left fun m _ => cell_entOf dx sx hs g m

/-- **The pass-0 segment cells are the segment piece's cells.** -/
theorem segTable_cells0 (p east : Bool) :
    (segTable 0 p east).map Entry.cell =
      (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR east ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p <;> cases east
  all_goals exact cells_entOf (-31) 31 (by decide) _ _

/-- **The pass-0 head cells are the head piece's cells.** -/
theorem headTable_cells0 (p : Bool) :
    (headTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf 1 (-1) (by decide) _ _
  · exact cells_entOf 1 (-1) (by decide) _ _

/-- A cell of the piece is the cell of a pass-0 entry. -/
theorem exists_of_cells {T : List Entry} {L : List Tile.Construction.Passes.Lift.Lift1J.Pt}
    (hT : T.map Entry.cell = L)
    {c : Tile.Construction.Passes.Lift.Lift1J.Pt} (hc : c ∈ L) : ∃ e ∈ T, e.cell = c := by
  rw [← hT] at hc
  exact List.mem_map.mp hc

end Tile.Construction.Passes.Fup.RouteTables



end

-- source: Tile.Construction.Prefix.ReaderProbeStationSides
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

/-- The store's final tile is retained by the northward-shift constructor. -/
theorem source_store_write (p b w : Bool) :
    nextReadGuard w ∈ Tile.Construction.Passes.Lift.ProbeGeometry.store p b w := by
  have hraw : pos 2 (Tile.Construction.Prefix.ProbeStore.sourceStoreY w) 0 ∈
      Tile.Construction.Passes.Lift.ProbeGeometry.rawStore p b w := by
    unfold Tile.Construction.Passes.Lift.ProbeGeometry.rawStore
    apply List.mem_append_right
    cases p <;> simp
  have hne : pos 2 (Tile.Construction.Prefix.ProbeStore.sourceStoreY w) 0 ≠
      pos (Tile.Construction.Prefix.ProbeStore.storeX p)
          (Tile.Construction.Prefix.ProbeStore.sourceStoreY w) 2 := by
    intro heq
    have h : (0 : ℤ) = 2 := congrFun heq (2 : Fin 3)
    omega
  unfold Tile.Construction.Passes.Lift.ProbeGeometry.store
  apply List.mem_flatMap.mpr
  refine ⟨pos 2 (Tile.Construction.Prefix.ProbeStore.sourceStoreY w) 0, hraw, ?_⟩
  rw [if_neg hne]
  simp only [List.mem_singleton]
  cases w <;> rfl

/-- The selected geometry contains the tile written by its store constructor. -/
theorem pwrite_mem (p : Parity) (s : PState) (b : Bool) :
    nextReadGuard (pdelta s b).1 ∈ (ptemplate p s b).map Prod.fst := by
  rw [ptemplate_fst, pgeoOf_shape, ← Tile.Construction.Passes.Lift.ProbeGeometry.source_geometry]
  unfold Tile.Construction.Passes.Lift.ProbeGeometry.positions
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact source_store_write _ _ _

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Passes.Fup.SeamTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.SeamTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

theorem readGuard_placed_one : ∀ (p b : Bool),
    ∃ e ∈ stationTable 0 p b, e.cell = shiftV (0, 17, 7) (readGuardCell b) := by
  intro p b
  refine exists_of_cells (stationTable_cells0 p b) ?_
  have e : shiftV (0, 17, 7) (readGuardCell b) =
      Tile.Geometry.Shear.shP (Tile.Geometry.Shear.nsP
        (Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY b)
        (2, Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY b, 0)) := by
    cases b <;> decide
  rw [e]
  exact Tile.Construction.Passes.Fup.Cells.station_store_end _ b b

theorem readGuard_placed : ∀ (j : Fin 9) (p b : Bool),
    ∃ e ∈ stationTable j p b, e.cell = shiftV (0, 17, 7) (readGuardCell b) := by
  intro j p b
  rw [stationTable_shift j p b]
  exact exists_shiftEntries (P := fun c => c = shiftV (0, 17, 7) (readGuardCell b))
    (readGuard_placed_one p b)

theorem exitGuard_placed_one : ∀ (p final : Bool),
    ∃ e ∈ segTable 0 p final, e.cell = shiftV (0, 17, 7) (exitGuardCell final) := by
  intro p final
  refine exists_of_cells (segTable_cells0 p final) ?_
  have e : shiftV (0, 17, 7) (exitGuardCell final) = Tile.Geometry.Shear.shP
      (31, (if final then 18 else 19 : ℤ), (if final then 1 else 0 : ℤ)) := by
    cases final <;> decide
  rw [e, List.map_append]
  exact List.mem_append_left _ (Tile.Construction.Passes.Fup.Cells.LoR_marker final)

theorem exitGuard_placed : ∀ (j : Fin 9) (p final : Bool),
    ∃ e ∈ segTable j p final, e.cell = shiftV (0, 17, 7) (exitGuardCell final) := by
  intro j p final
  rw [segTable_shift j p final]
  exact exists_shiftEntries (P := fun c => c = shiftV (0, 17, 7) (exitGuardCell final))
    (exitGuard_placed_one p final)

theorem headGuard_placed_one : ∀ (p : Bool),
    ∃ e ∈ headTable 0 p, e.cell = shiftV (0, 17, 7) ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) := by
  intro p
  refine exists_of_cells (headTable_cells0 p) ?_
  have e : shiftV (0, 17, 7) ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) = ((-1 : ℤ), (25 : ℤ), (11 : ℤ)) := by
    decide
  rw [e]
  exact Tile.Construction.Passes.Fup.Cells.HR_guard

theorem headGuard_placed : ∀ (j : Fin 9) (p : Bool),
    ∃ e ∈ headTable j p, e.cell = shiftV (0, 17, 7) ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) := by
  intro j p
  rw [headTable_shift j p]
  exact exists_shiftEntries (P := fun c => c = shiftV (0, 17, 7) ((-1 : ℤ), (8 : ℤ), (4 : ℤ)))
    (headGuard_placed_one p)

end Tile.Construction.Passes.Fup.SeamTables



end

-- source: Tile.Construction.Probe.Probe
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Probe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf)

open Tile.Construction.Probe.Word

/-- Every station deposits the bit at the end of its store constructor. -/
theorem probe_write_mem (p : Parity) (s : PState) (b : Bool) :
    nextReadGuard (pdelta s b).1 ∈ (localMoves p s b).map Prod.fst := by
  rw [localMoves_fst]
  exact pwrite_mem p s b

end Tile.Construction.Probe.Probe



end

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem dec_atE (v : Cell) (e : Entry) :
    dec (atE v e) = translateMove (cellPos v) (dec e) := by
  show (cellPos (addCell v e.cell), _) = (Position.translate (cellPos v) (cellPos e.cell), _)
  rw [cellPos_addCell]
  rfl

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Probe.ResetBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetBoxes

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox)

theorem entry_cell_map (L : List Entry) : L.map Entry.cell = L.map resetEntryPt := rfl

end Tile.Construction.Probe.ResetBoxes



end

-- source: Tile.Construction.Probe.ResetData
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

open Tile.Construction.Probe.ResetBoxes

open Tile.Checker.SegmentBoxes (Cover segBox)

/-- The cells of a piece, rewritten through the source path it translates. -/
theorem cells_of_points {L : List Entry} {P : List Cell} {d : ℤ}
    (hL : L.map resetEntryPt = P.map (resetShift d)) : L.map Entry.cell = P.map (resetShift d) := by
  rw [entry_cell_map, hL]

theorem colT_cells (p : Parity) (s : Bool) : (colT p s).map Entry.cell = colCells s := by
  cases s
  · change (resetLowerMid p ++ resetWest p ++ resetMfork p).map Entry.cell =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) ++
        (Tile.Construction.Prefix.Stitch.points .west).map (resetShift 31) ++ [(-1, 8, 5)]
    rw [List.map_append, List.map_append, cells_of_points (resetLowerMid_points p),
      cells_of_points (resetWest_points p), entry_cell_map (resetMfork p), resetMfork_points p]
  · change (resetLowerFirst p ++ resetWest p ++ resetMfork p).map Entry.cell =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) ++
        (Tile.Construction.Prefix.Stitch.points .west).map (resetShift 31) ++ [(-1, 8, 5)]
    rw [List.map_append, List.map_append, cells_of_points (resetLowerFirst_points p),
      cells_of_points (resetWest_points p), entry_cell_map (resetMfork p), resetMfork_points p]

theorem head_cells (p : Parity) :
    (resetHead p).map Entry.cell = (Tile.Construction.Prefix.ProbeResetLN.points .head).map
        (resetShift (-1)) :=
  cells_of_points (resetHead_points p)

/-- The cells the reset writes for the next row and the RET reader: the cap
`(31, 18, 1)` of the first lower path, the reset cell `(31, 19, 0)` of the
middle lower paths, the head marks `(-1, 25, 4)` and `(-1, 21, -1)`. -/
theorem writes_mem (p : Parity) :
    ((31, 18, 1) : Cell) ∈ (colT p true).map Entry.cell ∧
      ((31, 19, 0) : Cell) ∈ (colT p false).map Entry.cell ∧
      ((-1, 25, 4) : Cell) ∈ (resetHead p).map Entry.cell ∧
      ((-1, 21, -1) : Cell) ∈ (resetHead p).map Entry.cell := by
  have h : ((31, 18, 1) : Cell) ∈ colCells true ∧ ((31, 19, 0) : Cell) ∈ colCells false ∧
      ((-1, 25, 4) : Cell) ∈ (Tile.Construction.Prefix.ProbeResetLN.points .head).map
          (resetShift (-1)) ∧
      ((-1, 21, -1) : Cell) ∈ (Tile.Construction.Prefix.ProbeResetLN.points .head).map
          (resetShift (-1)) := by
    decide +kernel
  rw [colT_cells, colT_cells, head_cells]
  exact h

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Probe.Reset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem cp_zero (u : Cell) : cp 0 u = cellPos u := by
  obtain ⟨x, y, z⟩ := u
  simp [cp, addCell, col]

theorem cp_congr {a b : ℤ} (h : a = b) (u : Cell) : cp a u = cp b u := by rw [h]

theorem translate_col_cp (a c : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cp c u) = cp (a + c) u := by
  unfold cp
  rw [← cellPos_addCell]
  congr 1
  simp only [addCell, col, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem translate_col_cellPos (a : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cellPos u) = cp a u := by
  rw [← cp_zero u, translate_col_cp, add_zero]

/-- Every suffix length below the word length is the suffix of one station. -/
theorem exists_station_len (D : Driver 3 Label) :
    ∀ (w : List Bool) (s : D.State) (j : ℕ), j < w.length →
      ∃ t ∈ D.stations s w, t.2.2.length = j := by
  intro w
  induction w with
  | nil => intro s j hj; simp at hj
  | cons b w ih =>
      intro s j hj
      rcases Nat.lt_or_ge j w.length with hlt | hge
      · obtain ⟨t, ht, hl⟩ := ih (D.step s b) j hlt
        exact ⟨t, by rw [Tile.Construction.Passes.Driver.Driver.stations_cons]; exact
                        List.mem_cons_of_mem _ ht, hl⟩
      · have : j = w.length := by simp at hj; omega
        exact ⟨(s, b, w), by simp, this.symm⟩

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

/-- The cell `u` of the template of station `k` of the placed column driver. -/
theorem station_pos (p : Parity) (n k : ℕ) (u : Cell) :
    Position.translate ((resetDriver p n).origin k)
      (Position.translate (cellPos (col (-(n : ℤ)))) (cellPos u)) = cp ((k : ℤ) - n) u := by
  rw [resetDriver, Tile.Construction.Passes.Driver.Driver.offset_origin, return_origin,
      translate_col_cellPos,
    translate_col_cp]
  exact cp_congr (by ring) u

set_option backward.isDefEq.respectTransparency false in
theorem return_state_false (p : Parity) (n : ℕ) (u : List Bool) :
    ∀ t ∈ (resetDriver p n).stations false u, t.1 = false := by
  induction u with
  | nil => simp
  | cons b' u ih =>
      intro t ht
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact ih t ht

set_option backward.isDefEq.respectTransparency false in
/-- The stations of the column pass: the first (`true`) with `n` columns after
it, every later one (`false`) further west. -/
theorem reset_stations (p : Parity) (n : ℕ) :
    ∀ t ∈ (resetDriver p n).stations true (resetWord n),
      (t.1 = true ∧ t.2.2.length = n) ∨ (t.1 = false ∧ t.2.2.length < n) := by
  intro t ht
  rw [resetWord, List.replicate_succ, Tile.Construction.Passes.Driver.Driver.stations_cons,
      List.mem_cons] at ht
  rcases ht with rfl | ht
  · left
    exact ⟨rfl, by simp⟩
  · right
    refine ⟨return_state_false p n _ t ht, ?_⟩
    have := (resetDriver p n).stations_length_lt _ _ t ht
    simpa using this

/-- A column entry is a placement of the column pass. -/
theorem col_mem (S : System 3 Label) (p : Parity) (n k : ℕ) (e : Entry)
    (he : (k = n ∧ e ∈ colT p true) ∨ (k < n ∧ e ∈ colT p false)) :
    ∃ pl ∈ (resetDriver p n).passSchedule S true (resetWord n),
      pl.position = cp ((k : ℤ) - n) e.cell := by
  obtain ⟨t, ht, htl⟩ := exists_station_len (resetDriver p n) (resetWord n) true k
    (by rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [resetWord] <;> omega)
  refine ⟨Move.toPlacement S (translateMove ((resetDriver p n).origin t.2.2.length)
    (translateMove (cellPos (col (-(n : ℤ)))) (dec e))), ?_, ?_⟩
  · apply ((resetDriver p n).mem_passSchedule S true _ _).mpr
    refine ⟨t, ht, translateMove (cellPos (col (-(n : ℤ)))) (dec e), ?_, rfl⟩
    show _ ∈ (mv (colT p t.1)).map (translateMove (cellPos (col (-(n : ℤ)))))
    have hmem : e ∈ colT p t.1 := by
      rcases reset_stations p n t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases he with ⟨_, he⟩ | ⟨hk, _⟩
        · rw [h1]; exact he
        · omega
      · rcases he with ⟨hk, _⟩ | ⟨_, he⟩
        · omega
        · rw [h1]; exact he
    exact List.mem_map.mpr ⟨dec e, List.mem_map.mpr ⟨e, hmem, rfl⟩, rfl⟩
  · show Position.translate ((resetDriver p n).origin t.2.2.length)
      (Position.translate (cellPos (col (-(n : ℤ)))) (cellPos e.cell)) = _
    rw [station_pos, htl]

theorem probe_origin_cp (p : Parity) (m : ℕ) (u : Cell) :
    Position.translate ((probeDriver p).origin m) (cellPos u) = cp (-(m : ℤ)) u := by
  have h : (probeDriver p).origin m = cellPos (col (-(m : ℤ))) := by
    funext i
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
    fin_cases i <;> simp [probeDriver, cellPos, col, pos] <;> ring
  rw [h, translate_col_cellPos]

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Probe.RowChainData
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset

open Tile.Construction.Probe.RowReset (posCell pgCells probeBoxes shapeBoxes)

open Tile.Construction.Probe.ResetBoxes (tailBoxes colBoxes headBoxes)

open Tile.Checker.SegmentBoxes (Box Cover sepAllB shift shiftBox segBox)

/-- The head path places `(-1, 18, 0)`, the parent cell of the next row's
first station: it is the last entry of the head path. -/
theorem head_parent_mem (p : Parity) : ((-1, 18, 0) : Cell) ∈ (resetHead p).map Entry.cell := by
  cases p
  · have h : (resetHead .even)[50]? = some ((-1), 18, 0, 105856) := by decide
    exact List.mem_map.mpr ⟨_, List.mem_iff_getElem?.mpr ⟨50, h⟩, Eq.refl _⟩
  · have h : (resetHead .odd)[50]? = some ((-1), 18, 0, 105871) := by decide
    exact List.mem_map.mpr ⟨_, List.mem_iff_getElem?.mpr ⟨50, h⟩, Eq.refl _⟩

end Tile.Construction.Probe.RowChain



end

-- source: Tile.Construction.Probe.RowChain
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowReset

/-- Offsetting the station templates leaves the horizontal station origins unchanged. -/
theorem next_origin (p : Parity) (j : ℕ) :
    (nextDriver p).origin j = (probeDriver p.flip).origin j :=
  Tile.Construction.Passes.Driver.Driver.offset_origin _ _

/-- The origins of the PROBE6 drivers do not depend on the parity. -/
theorem origin_parity (p p' : Parity) (j : ℕ) :
    (probeDriver p).origin j = (probeDriver p').origin j := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply,
      Tile.Construction.Passes.Driver.Driver.origin_apply]
  rfl

/-- A probe pass writes exactly one symbol per input symbol, so corresponding stations have the same
suffix lengths. -/
theorem prun_length (s : PState) (w : List Bool) : (prun s w).1.length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => simp [prun, ih]

set_option backward.isDefEq.respectTransparency false in
/-- **Bit alignment.**  The station of the next row with suffix length `j`
reads the bit written by the station of the current row with suffix length
`j`. -/
theorem stations_align (p p' : Parity) (v : Position 3) :
    ∀ (u : List Bool) (s s' : PState) (b : Bool),
    ∀ t0 ∈ (probeDriver p).stations s (b :: u),
    ∀ t ∈ ((probeDriver p').offset v).stations s' ((prun s (b :: u)).1),
      t0.2.2.length = t.2.2.length → t.2.1 = (pdelta t0.1 t0.2.1).1 := by
  intro u
  induction u with
  | nil =>
      intro s s' b t0 ht0 t ht _
      simp only [Tile.Construction.Passes.Driver.Driver.stations_cons,
          Tile.Construction.Passes.Driver.Driver.stations_nil, List.mem_singleton] at ht0
      subst ht0
      have ht' : t ∈ ((probeDriver p').offset v).stations s' [(pdelta s b).1] := ht
      simp only [Tile.Construction.Passes.Driver.Driver.stations_cons,
          Tile.Construction.Passes.Driver.Driver.stations_nil, List.mem_singleton] at ht'
      subst ht'
      rfl
  | cons b' u ih =>
      intro s s' b t0 ht0 t ht hl
      have ht' : t ∈ ((probeDriver p').offset v).stations s'
          ((pdelta s b).1 :: (prun (pdelta s b).2 (b' :: u)).1) := ht
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht0 ht'
      have hlen := prun_length (pdelta s b).2 (b' :: u)
      rcases ht0 with rfl | ht0 <;> rcases ht' with rfl | ht'
      · rfl
      · have := ((probeDriver p').offset v).stations_length_lt _ _ t ht'
        rw [hlen] at this
        have hl' : (b' :: u).length = t.2.2.length := hl
        omega
      · have := (probeDriver p).stations_length_lt _ _ t0 ht0
        have hl' : t0.2.2.length = (prun (pdelta s b).2 (b' :: u)).1.length := hl
        rw [hlen] at hl'
        omega
      · exact ih (pdelta s b).2 _ b' t0 ht0 t ht' hl

/-- Translation by one generation agrees with the integer-cell operation used by the separation
certificates. -/
theorem translate_up (q : Position 3) :
    Position.translate (pos 0 17 0) q = cellPos (upCell (posCell q)) := by
  funext i
  fin_cases i <;> simp [cellPos, upCell, posCell, pos, Position.translate_apply] <;> ring

end Tile.Construction.Probe.RowChain



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Chain.ProbeCut

/-- The parity changes exactly once between adjacent generations. -/
@[simp] theorem rowParity_succ (k : ℕ) : rowParity (k + 1) = (rowParity k).flip := rfl

/-- Each value digit occupies six stations in the encoded probe word. -/
theorem bitSymbols_length (ds : List Bool) :
    (ds.flatMap Tile.Construction.Prefix.ReaderWord.bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
      simp [List.flatMap_cons, Tile.Construction.Prefix.ReaderWord.bitSym, ih, Nat.mul_add]

/-- The probe tail has two separators and an end symbol, each six bits long. -/
theorem probeTail_length (ds : List Bool) (k : ℕ) :
    (probeTail ds k).length = 6 * ds.length + 18 := by
  simp only [probeTail, probeWord, List.tail_cons, List.length_append]
  rw [bitSymbols_length, rowWord_length]
  simp only [Tile.Construction.Prefix.ReaderWord.sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- Decrementing the value field leaves the physical row length fixed. -/
theorem probeTail_length_succ (ds : List Bool) (k : ℕ) :
    (probeTail ds (k + 1)).length = (probeTail ds k).length := by
  rw [probeTail_length, probeTail_length]

/-- The full word starts with the fixed true launch bit. -/
theorem probeWord_eq_cons_tail (ds : List Bool) (k : ℕ) :
    probeWord (rowWord ds k) = true :: probeTail ds k := rfl

/-- Consecutive template offsets differ by exactly one generation. -/
theorem rowOffset_succ (n m : ℕ) (ds : List Bool) (k : ℕ) :
    rowOffset n m ds (k + 1) =
      Position.translate (rowOffset n m ds k) (pos 0 17 0) := by
  funext i
  fin_cases i <;>
    simp [rowOffset, probeTail_length_succ, Position.translate_apply, pos] <;> ring

end Tile.Construction.Probe.RowFrame



end

-- source: Tile.Construction.Probe.RowTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM.TranslationDynamics

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

/-- Every state of the shifted prefix is the corresponding translated state. -/
@[simp] theorem shiftPrefix_state {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) (i : Fin (N + 1)) :
    (shiftPrefix v F).state i = shiftState S v (F.state i) := rfl

/-- Template offsets preserve the automaton's indexed station list. -/
theorem offset_stations (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (w : List Bool) :
    (D.offset v).stations s w = D.stations s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
      simpa only [Tile.Construction.Passes.Driver.Driver.stations_cons,
          Tile.Construction.Passes.Driver.Driver.offset] using
        congrArg (fun tail => (s, b, w) :: tail) (ih (D.step s b))

/-- Membership transport with the station element type fixed explicitly.
This avoids simplifying the dependent `Driver.State` projection. -/
theorem mem_offset_stations_iff (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool) :
    t ∈ (D.offset v).stations s w ↔ t ∈ D.stations s w := by
  exact Iff.of_eq (congrArg (fun xs : List (D.State × Bool × List Bool) => t ∈ xs)
    (offset_stations D v s w))

/-- Translating a pass's schedule is the schedule of the offset driver. -/
theorem offset_passSchedule (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (s : D.State) (w : List Bool) :
    (D.offset v).passSchedule S s w =
      (D.passSchedule S s w).map (shiftPlacement S v) := by
  set_option backward.isDefEq.respectTransparency false in
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
        rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons,
            Tile.Construction.Passes.Driver.Driver.passSchedule_cons, List.map_append]
        have htail := ih (D.step s b)
        change (D.offset v).stationSchedule S s b w.length ++
            (D.offset v).passSchedule S (D.step s b) w = _
        rw [htail]
        congr 1
        simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
            Tile.Construction.Passes.Driver.Driver.offset_placed, List.map_map]
        rfl

end Tile.Construction.Probe.RowTransport



end

-- source: Tile.Construction.Probe.RowProducers
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowProducers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowChain

open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowTransport

/-- Every cell of the reset head has an actual placement at the first column. -/
theorem reset_head_cell_mem (S : System 3 Label) (p : Parity) (r : ℕ) (c : Cell)
    (hc : c ∈ (resetHead p).map Entry.cell) :
    ∃ pl ∈ resetSchedule S p r, pl.position = cp (-(r : ℤ)) c := by
  obtain ⟨e, he, hec⟩ := List.mem_map.mp hc
  refine ⟨Move.toPlacement S (dec (atE (col (-(r : ℤ))) e)), ?_, ?_⟩
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr
      ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩)
  · change cp (-(r : ℤ)) e.cell = _
    rw [hec]

/-- The first reset column writes the successor's final exit guard. -/
theorem reset_cap_mem (S : System 3 Label) (p : Parity) (r : ℕ) :
    ∃ pl ∈ resetSchedule S p r,
      pl.position = Position.translate (pos 0 17 0) (pos 31 1 1) := by
  obtain ⟨e, he, hec⟩ := List.mem_map.mp (writes_mem p).1
  obtain ⟨pl, hpl, hpos⟩ := col_mem S p r r e (Or.inl ⟨rfl, he⟩)
  refine ⟨pl, List.mem_append_left _ (List.mem_append_right _ hpl), ?_⟩
  rw [hpos, hec, sub_self, cp_zero]
  funext i
  fin_cases i <;> simp [cellPos, pos, Position.translate_apply]

/-- A middle reset column writes its successor's nonfinal exit guard. -/
theorem reset_middle_mem (S : System 3 Label) (p : Parity) (r j : ℕ)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    ∃ pl ∈ resetSchedule S p r,
      pl.position = Position.translate (pos 0 17 0)
        (Position.translate ((probeDriver p.flip).origin j) (pos 31 2 0)) := by
  obtain ⟨e, he, hec⟩ := List.mem_map.mp (writes_mem p).2.1
  obtain ⟨pl, hpl, hpos⟩ := col_mem S p r (r - j) e (Or.inr ⟨by omega, he⟩)
  refine ⟨pl, List.mem_append_left _ (List.mem_append_right _ hpl), ?_⟩
  rw [hpos, hec, Nat.cast_sub hjr]
  funext i
  fin_cases i <;>
    simp [cp, addCell, col, cellPos, pos, Position.translate_apply, probeDriver,
      Tile.Construction.Passes.Driver.Driver.origin_apply] <;> ring

/-- Every successor occupied requirement is a placement in the preceding
probe/reset schedule. No cut, configuration, or forced-prefix premise is used. -/
theorem next_occupied_has_placement (S : System 3 Label) (p : Parity)
    (u : List Bool) (s : PState) (b : Bool) (q : Position 3)
    (hq : q ∈ (nextDriver p).cutOccupied pInitial (pdelta s b).1
      (prun (pdelta s b).2 u).1) :
    ∃ pl ∈ (probeDriver p).passSchedule S s (b :: u) ++ resetSchedule S p u.length,
      pl.position = q := by
  have hlen : (prun (pdelta s b).2 u).1.length = u.length := prun_length _ _
  have hword : (prun s (b :: u)).1 =
      (pdelta s b).1 :: (prun (pdelta s b).2 u).1 := rfl
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨t, ht, hq⟩ := mem_listUnion.mp hq
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    have ht' : t ∈ (nextDriver p).stations pInitial (prun s (b :: u)).1 := by
      rw [hword]
      exact ht
    have hjle : t.2.2.length ≤ u.length := by
      have := (nextDriver p).stations_length_lt _ _ t ht
      rw [List.length_cons, hlen] at this
      omega
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hq0
    rw [next_origin]
    rcases Finset.mem_insert.mp hq1 with rfl | hq1
    · have hj : t.2.2.length < (b :: u).length := by simp only [List.length_cons]; omega
      obtain ⟨t0, ht0, hl0⟩ := exists_station_len (probeDriver p) (b :: u) s _ hj
      have hbit := stations_align p p.flip (pos 0 17 0) u s pInitial b t0 ht0 t ht' hl0
      obtain ⟨move, hm, hpos⟩ := List.mem_map.mp (probe_write_mem p t0.1 t0.2.1)
      refine ⟨Move.toPlacement S (translateMove ((probeDriver p).origin t0.2.2.length) move),
        List.mem_append_left _ ?_, ?_⟩
      · exact ((probeDriver p).mem_passSchedule S s _ _).mpr ⟨t0, ht0, move, hm, rfl⟩
      · change Position.translate ((probeDriver p).origin t0.2.2.length) move.1 = _
        rw [hpos, hl0, origin_parity p p.flip, hbit]
        congr 1
        cases (pdelta t0.1 t0.2.1).1 <;> funext i <;> fin_cases i <;>
          simp [nextReadGuard, readGuard, pos, Position.translate_apply]
    · rw [Finset.mem_singleton] at hq1
      subst hq1
      cases hE : t.2.2.isEmpty
      · have hj1 : 1 ≤ t.2.2.length := by
          rcases h : t.2.2 with _ | ⟨_, _⟩
          · rw [h] at hE; simp at hE
          · simp
        obtain ⟨pl, hpl, hp⟩ := reset_middle_mem S p u.length t.2.2.length hj1 hjle
        refine ⟨pl, List.mem_append_right _ hpl, ?_⟩
        rw [hp, Tile.Construction.Passes.Driver.translate_comm]
        simp [exitGuard, hE]
      · have hj0 : t.2.2.length = 0 := by
          rcases h : t.2.2 with _ | ⟨_, _⟩
          · rfl
          · rw [h] at hE; simp at hE
        obtain ⟨pl, hpl, hp⟩ := reset_cap_mem S p u.length
        refine ⟨pl, List.mem_append_right _ hpl, ?_⟩
        rw [hj0, Tile.Construction.Passes.Driver.Driver.origin_zero, translate_zero, hp]
        simp [exitGuard, hE]
  · obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hq0
    have heq : q1 = pos (-1) 1 0 := Finset.mem_singleton.mp hq1
    subst heq
    obtain ⟨pl, hpl, hp⟩ := reset_head_cell_mem S p u.length _ (head_parent_mem p)
    refine ⟨pl, List.mem_append_right _ hpl, ?_⟩
    rw [hp, next_origin, hlen, translate_up, probe_origin_cp]
    simp [upCell, Tile.Construction.Probe.RowReset.posCell, pos]

/-- An occupied requirement of an offset driver is a translated occupied
requirement of the original driver, including both carried and parent cells. -/
theorem offset_cutOccupied_subset (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (b : Bool) (w : List Bool) :
    (D.offset v).cutOccupied s b w ⊆ (D.cutOccupied s b w).image (Position.translate v) := by
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨t, ht, hq⟩ := mem_listUnion.mp hq
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hq0
    rw [Tile.Construction.Passes.Driver.Driver.offset_origin,
        Tile.Construction.Passes.Driver.translate_comm]
    apply Finset.mem_image_of_mem
    apply Finset.mem_union_left
    exact mem_listUnion.mpr ⟨t, (mem_offset_stations_iff D v s (b :: w) t).mp ht,
      Finset.mem_image_of_mem _ hq1⟩
  · obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hq0
    rw [Tile.Construction.Passes.Driver.Driver.offset_origin,
        Tile.Construction.Passes.Driver.translate_comm]
    exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq1))

/-- Occupied-cell data compose under two offsets without rewriting the
dependent driver object. Only station lists and finite images are normalized. -/
theorem offset_offset_cutOccupied (D : Driver 3 Label) (u v : Position 3)
    (s : D.State) (b : Bool) (w : List Bool) :
    ((D.offset u).offset v).cutOccupied s b w =
      (D.offset (Position.translate v u)).cutOccupied s b w := by
  have hp (q : Position 3) : Position.translate v (Position.translate u q) =
      Position.translate (Position.translate v u) q :=
    Position.translate_translate v u q
  unfold Tile.Construction.Passes.Driver.Driver.cutOccupied
  rw [offset_stations (D.offset u) v s (b :: w)]
  rw [offset_stations D u s (b :: w)]
  rw [offset_stations D (Position.translate v u) s (b :: w)]
  simp only [Tile.Construction.Passes.Driver.Driver.offset_origin]
  simp only [Tile.Construction.Passes.Driver.Driver.offset, Finset.image_image, Function.comp_def,
      hp]

/-- The successor-frame identity specialized to occupied cells over `PState`.
The only final equality transported is equality of offset vectors. -/
theorem rowDriver_succ_cutOccupied (n m : ℕ) (ds : List Bool) (k : ℕ)
    (s : PState) (b : Bool) (w : List Bool) :
    (rowDriver n m ds (k + 1)).cutOccupied s b w =
      ((nextDriver (rowParity k)).offset (rowOffset n m ds k)).cutOccupied s b w := by
  unfold rowDriver Tile.Construction.Probe.RowChain.nextDriver
  rw [rowParity_succ]
  calc
    ((probeDriver (rowParity k).flip).offset
        (rowOffset n m ds (k + 1))).cutOccupied s b w =
      ((probeDriver (rowParity k).flip).offset
        (Position.translate (rowOffset n m ds k) (pos 0 17 0))).cutOccupied s b w :=
      congrArg
        (fun z => ((probeDriver (rowParity k).flip).offset z).cutOccupied s b w)
        (rowOffset_succ n m ds k)
    _ =
      (((probeDriver (rowParity k).flip).offset (pos 0 17 0)).offset
        (rowOffset n m ds k)).cutOccupied s b w :=
      (offset_offset_cutOccupied (probeDriver (rowParity k).flip)
        (pos 0 17 0) (rowOffset n m ds k) s b w).symm

/-- A listed placement contributes its position to the driver's exact write
set. Keeping the driver abstract avoids unfolding concrete probe templates. -/
theorem placement_mem_passCells (D : Driver 3 Label) (S : System 3 Label)
    (s : D.State) (b : Bool) (w : List Bool) (pl : S.Placement)
    (hpl : pl ∈ D.passSchedule S s (b :: w)) :
    pl.position ∈ D.passCells S s b w := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨pl, hpl, rfl⟩)

/-- Translating an actual placement puts its translated position into the
offset driver's write set, using only the schedule translation theorem. -/
theorem placement_mem_offset_passCells (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (s : D.State) (b : Bool) (w : List Bool) (pl : S.Placement)
    (hpl : pl ∈ D.passSchedule S s (b :: w)) :
    Position.translate v pl.position ∈ (D.offset v).passCells S s b w := by
  apply placement_mem_passCells (D.offset v) S s b w (shiftPlacement S v pl)
  rw [offset_passSchedule]
  exact List.mem_map.mpr ⟨pl, hpl, rfl⟩

/-- The probe effect exposes precisely its offset driver's write set. This
projection identity does not inspect any concrete station template. -/
theorem probeEffect_mustWrite_eq (S : System 3 Label) (n m : ℕ)
    (ds : List Bool) (k : ℕ) :
    (probeEffect S n m ds k).mustWrite =
      ((probeDriver (rowParity k)).offset (rowOffset n m ds k)).passCells
        S pInitial true (probeTail ds k) := by
  simp only [probeEffect, rowDriver]

/-- Every occupied need of row `k + 1` has an actual producer in row `k`
or its reset. Word linkage identifies exactly the read guard that was written. -/
theorem successor_occupied_has_producer (S : System 3 Label) (n m : ℕ)
    (ds : List Bool) (hds : ds ≠ []) (k : ℕ) (hk : k < val ds) :
    (rowDriver n m ds (k + 1)).cutOccupied pInitial true (probeTail ds (k + 1)) ⊆
      (probeEffect S n m ds k).mustWrite ∪
        (resetEffectAt S (rowOffset n m ds k) (rowParity k) (probeTail ds k).length).mustWrite := by
  have hw := (probe_rows ds hds k (le_of_lt hk)).1
  rw [probeWord_eq_cons_tail, probeWord_eq_cons_tail] at hw
  have hcons : (pdelta pInitial true).1 :: (prun (pdelta pInitial true).2
      (probeTail ds k)).1 = true :: probeTail ds (k + 1) := hw
  obtain ⟨h1, h2⟩ := List.cons.inj hcons
  intro q hq
  rw [rowDriver_succ_cutOccupied] at hq
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp
    (offset_cutOccupied_subset (nextDriver (rowParity k)) (rowOffset n m ds k)
      pInitial true (probeTail ds (k + 1)) hq)
  have hlocal : q0 ∈ (nextDriver (rowParity k)).cutOccupied pInitial
      (pdelta pInitial true).1 (prun (pdelta pInitial true).2 (probeTail ds k)).1 := by
    simpa only [h1, h2] using hq0
  obtain ⟨pl, hpl, hp⟩ := next_occupied_has_placement S (rowParity k)
    (probeTail ds k) pInitial true q0 hlocal
  rcases List.mem_append.mp hpl with hpl | hpl
  · apply Finset.mem_union_left
    rw [probeEffect_mustWrite_eq, ← hp]
    exact placement_mem_offset_passCells (probeDriver (rowParity k)) S
      (rowOffset n m ds k) pInitial true (probeTail ds k) pl hpl
  · apply Finset.mem_union_right
    change _ ∈ ((resetScheduleAt S (rowOffset n m ds k) (rowParity k)
      (probeTail ds k).length).map (·.position)).toFinset
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨shiftPlacement S (rowOffset n m ds k) pl, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
    · change Position.translate _ pl.position = _
      rw [hp]

end Tile.Construction.Probe.RowProducers



end

-- source: Tile.Construction.Intake.TailRuns
section

open Tile.Construction.Return.RetNativeJ (rotD rotP claimPos)

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Intake.TailRuns

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

section Coupling

open Tile.Construction.Probe.Word (val)

open Tile.Construction.Model.Params (paddedBitsLE)

/-- The value of padded little-endian digits. -/
theorem val_paddedBitsLE : ∀ (w v : ℕ), val (paddedBitsLE w v) = v % 2 ^ w
  | 0, v => by simp [paddedBitsLE, val, Nat.mod_one]
  | w + 1, v => by
      simp only [paddedBitsLE, val]
      rw [val_paddedBitsLE w (v / 2), pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

/-- **The height fits its width** (the width fixed point). -/
theorem heightR5_lt (n : ℕ) : Tile.Construction.Model.Scale.heightR5 n < 2 ^
    (Tile.Construction.Model.Scale.widths n).2 := by
  have hf := congrArg Prod.snd (Tile.Construction.Model.Scale.widths_fixed n)
  simp only [Tile.Construction.Model.Scale.widthStep] at hf
  have hs := Nat.lt_size_self (Tile.Construction.Model.Scale.heightR5 n)
  have hle : Nat.size (Tile.Construction.Model.Scale.heightR5 n) ≤
      (Tile.Construction.Model.Scale.widths n).2 := by
    rw [← hf]; exact le_max_right _ _
  exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hle)

/-- **The delivered probe digits encode the block height.** -/
theorem val_seedProbe (n : ℕ) :
    val (Tile.Construction.Seed.MacroSeedWord.seedProbe n) =
        Tile.Construction.Model.Scale.heightR5 n := by
  rw [Tile.Construction.Seed.MacroSeedWord.seedProbe, val_paddedBitsLE]
  exact Nat.mod_eq_of_lt (heightR5_lt n)

end Coupling

section Bridge

open Tile.Construction.Race.Race55Source (aIn aOut nativeTile)

open Tile.Construction.Intake.TailConcrete (apexOff apexTile)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

open Tile.Construction.Passes.Choice (Entry)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Bridge

end Tile.Construction.Intake.TailRuns



end

-- source: Tile.Construction.Reset.TailHead
section

set_option autoImplicit false

namespace Tile.Construction.Reset.TailHead

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory

theorem resetTail_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetTail p =
      (List.finRange 13).map (tailEntry p) ++ [forkEntry p true] := by
  cases p <;> rfl

theorem resetHead_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetHead p =
      (List.finRange 51).map (headEntry p) := by
  cases p <;> rfl

theorem tail_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    (renderEntry (tailEntry p i)).1 = (tailSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem head_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    (renderEntry (headEntry p i)).1 = (headSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem fork_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    (renderEntry (forkEntry p first)).1 =
      (forkSourceMove p first).1 := by
  cases first <;> cases p <;>
    funext axis <;> fin_cases axis <;> rfl

/-- Six-face equality for all thirteen actual serial tail occurrences.
The fourteenth numeric row is separately proved to be the first fork. -/
theorem tail_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    rawTail p i = Tile.Construction.Prefix.ProbeResetLN.faces (tailRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- All 51 actual head rows, including the last opposite-parity launch. -/
theorem head_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    rawHead p i = Tile.Construction.Prefix.ProbeResetLN.faces (headRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Both fork classes in the existing Probe source grammar. -/
theorem fork_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    rawFork p first = Tile.Construction.Prefix.ProbeResetLN.faces (forkRole p first) := by
  cases p <;> cases first <;> decide +kernel

/-- Ordered original 14-entry tail, not a fictitious 13-entry reset. -/
theorem numeric_tail_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetTail p).map renderEntry =
      (List.finRange 13).map (tailSourceMove p) ++
        [forkSourceMove p true] := by
  rw [resetTail_entries, List.map_append, List.map_map, List.map_singleton]
  have hs :
      (List.finRange 13).map (renderEntry ∘ tailEntry p) =
        (List.finRange 13).map (tailSourceMove p) := by
    apply List.map_congr_left
    intro i _
    exact Prod.ext (tail_position p i) (tail_numeric_spell p i)
  have hf : renderEntry (forkEntry p true) = forkSourceMove p true :=
    Prod.ext (fork_position p true) (fork_numeric_spell p true)
  rw [hs, hf]

theorem numeric_head_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetHead p).map renderEntry =
      (List.finRange 51).map (headSourceMove p) := by
  rw [resetHead_entries, List.map_map]
  apply List.map_congr_left
  intro i _
  exact Prod.ext (head_position p i) (head_numeric_spell p i)

theorem renderEntry_atE (v : Tile.Construction.Chain.Chain.Cell)
    (e : Tile.Construction.Chain.Chain.Entry) :
    renderEntry (Tile.Construction.Chain.Chain.atE v e) =
      translateMove (Tile.Construction.Chain.Chain.cellPos v) (renderEntry e) := by
  unfold renderEntry
  rw [Tile.Construction.Chain.Chain.dec_atE]
  rfl

theorem numeric_head_source_list_atE (v : Tile.Construction.Chain.Chain.Cell)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    ((Tile.Construction.Prefix.Q6serGen.resetHead p).map (Tile.Construction.Chain.Chain.atE v)).map
        renderEntry =
      ((List.finRange 51).map (headSourceMove p)).map
        (translateMove (Tile.Construction.Chain.Chain.cellPos v)) := by
  calc
    _ = ((Tile.Construction.Prefix.Q6serGen.resetHead p).map renderEntry).map
        (translateMove (Tile.Construction.Chain.Chain.cellPos v)) := by
      simp only [List.map_map, Function.comp_def, renderEntry_atE]
    _ = _ := by rw [numeric_head_source_list]

end

end Tile.Construction.Reset.TailHead



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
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

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailCellSim

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem renderMove_fst (s : Fin 4) (L : List (PhysicalMove 3 String)) :
    (L.map (renderMove s)).map Prod.fst = L.map Prod.fst := by
  simp only [List.map_map, Function.comp_def, renderMove]

theorem tailMovesS_pos (s : Fin 4) (p : Parity) :
    (tailMovesS s p).map Prod.fst = (Tile.Construction.Probe.Reset.tailMoves p).map Prod.fst := by
  unfold tailMovesS Tile.Construction.Probe.Reset.tailMoves
  rw [renderMove_fst, ← Tile.Construction.Reset.TailHead.numeric_tail_source_list]
  simp only [mv, List.map_map, Function.comp_def]
  rfl

theorem headMovesS_pos (s : Fin 4) (p : Parity) (n : ℕ) :
    (headMovesS s p n).map Prod.fst = (Tile.Construction.Probe.Reset.headMoves p n).map
        Prod.fst := by
  have h := congrArg (List.map Prod.fst)
    (Tile.Construction.Reset.TailHead.numeric_head_source_list_atE (col (-(n : ℤ))) p)
  simp only [List.map_map, Function.comp_def] at h
  unfold headMovesS Tile.Construction.Probe.Reset.headMoves
  simp only [mv, atL, List.map_map, Function.comp_def]
  have e1 : ∀ x : Fin 51,
      (translateMove (cellPos (col (-(n : ℤ))))
        (renderMove s (Tile.Construction.Reset.TailHead.headSourceMove p x))).1 =
      (translateMove (cellPos (col (-(n : ℤ))))
        (Tile.Construction.Reset.TailHead.headSourceMove p x)).1 := fun _ => rfl
  simp only [e1]
  rw [← h]
  rfl

theorem placements_pos {S : System 3 String}
    {SN : System 3 Tile.Construction.Prefix.Q6serGen.Label}
    (L : List (PhysicalMove 3 String)) (LN : List (PhysicalMove 3
        Tile.Construction.Prefix.Q6serGen.Label))
    (h : L.map Prod.fst = LN.map Prod.fst) :
    (L.map (Move.toPlacement S)).map (·.position) =
      (LN.map (Move.toPlacement SN)).map (·.position) := by
  simpa only [List.map_map, Function.comp_def, Move.toPlacement_position] using h

/-- **The structural reset has the cells of the numeric reset.** -/
theorem resetScheduleS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (p : Parity) (n : ℕ) :
    (resetScheduleS S s p n).map (·.position) =
      (Tile.Construction.Probe.Reset.resetSchedule SN p n).map (·.position) := by
  unfold resetScheduleS Tile.Construction.Probe.Reset.resetSchedule
  simp only [List.map_append]
  rw [placements_pos _ _ (tailMovesS_pos s p), placements_pos _ _ (headMovesS_pos s p n)]
  congr 2
  exact (resetSim s p n).passSchedule_positions S SN true _

theorem resetScheduleAtS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (v : Position 3) (s : Fin 4) (p : Parity) (r : ℕ) :
    (resetScheduleAtS S v s p r).map (·.position) =
      (Tile.Construction.Probe.RowLedger.resetScheduleAt SN v p r).map (·.position) := by
  unfold resetScheduleAtS Tile.Construction.Probe.RowLedger.resetScheduleAt
  have h := congrArg (List.map (Position.translate v)) (resetScheduleS_positions S SN s p r)
  simpa only [List.map_map, Function.comp_def] using h

end Tile.Construction.Probe.TailSim



end

-- source: Tile.Construction.Probe.TailSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSchedule

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Probe.TailSim

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Model.PayloadScale (r5C r5M)

noncomputable section

theorem sourceState_pInitial :
    Tile.Construction.Passes.Lift.ProbeState.sourceState
        Tile.Construction.Prefix.Q6serGen.pInitial =
        Tile.Construction.Prefix.ProbeState.State.head := rfl

theorem rowSchedule_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) (w : List Bool) :
    ((rowDriverS s n m ds k).passSchedule S Tile.Construction.Prefix.ProbeState.State.head w).map
        (·.position) =
      ((Tile.Construction.Probe.RowFrame.rowDriver n m ds k).passSchedule SN
          Tile.Construction.Prefix.Q6serGen.pInitial w).map
        (·.position) := by
  rw [← sourceState_pInitial]
  exact (rowSim s n m ds k).passSchedule_positions S SN Tile.Construction.Prefix.Q6serGen.pInitial w

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Probe.TailSchedule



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

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Tower.EntryAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.EntryAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- A source registered in a tower of height `rank c` is the source of a registration strictly
earlier than `c` (the unfolded `SeenBefore (prevOf T c hc)`). -/
theorem seen_of_reg (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    {s : AuthSource code hcode hseed} (h : Reg T s) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      (prevOf T c hc a ha).source = s := by
  obtain ⟨a, ha, hs⟩ := h
  exact ⟨a, hc ▸ ha, hs⟩

/-- **The edge data of every tower registration.** -/
theorem back (T : Tower raw n) (a : history.NonseedOccurrence) (ha : history.rank a < n) :
    (∃ x, (raw.parent a).atom.ref = .seed x ∧
      (T.1 a ha).source.Initial (raw.parent a).atom.ref (.birth (history.rank a))) ∨
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank a),
      AuthSourceEdge (.birth (history.rank a)) (T.1 p (lt_trans hp ha)).source
        (T.1 a ha).source := by
  obtain ⟨-, hs, hb⟩ := (T.2 a ha).2.1
  cases href : (raw.parent a).atom.ref with
  | seed x =>
    left
    refine ⟨x, rfl, ?_⟩
    have h := hs x href
    rw [href] at h
    exact h
  | birth m =>
    right
    obtain ⟨p, hp, -, he⟩ := hb m href
    exact ⟨p, hp, he⟩

section Receiver

variable {ctx : ReceiverContext code}

/-- Phase bounds: probe rows are at most `height`, reset rows below it. -/
theorem rPhase_bound (R : ReceiverRole hcode hseed ctx) :
    (∀ r i, R = .probe r i → r.val ≤ ctx.height) ∧ (∀ r i, R = .reset r i → r.val <
        ctx.height) := by
  refine ⟨fun r i _ => Nat.lt_succ_iff.mp r.isLt, fun r i _ => r.isLt⟩

/-- **The keys determine the role.** -/
theorem key_inj {R R' : ReceiverRole hcode hseed ctx} (hp : rPhase R' = rPhase R)
    (hc : rCol R' = rCol R) (hi : rIdx R' = rIdx R) : R' = R := by
  have hb' := rPhase_bound R'
  have hb := rPhase_bound R
  cases R' with
  | q6 c' i' =>
    cases R with
    | q6 c i =>
      simp only [rCol, rIdx] at hc hi
      obtain rfl : c' = c := Fin.ext hc
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | chain i' =>
    cases R with
    | chain i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | probe r' i' =>
    have hr' := hb'.1 r' i' rfl
    cases R with
    | probe r i =>
      simp only [rPhase, rIdx] at hp hi
      obtain rfl : r' = r := Fin.ext (by omega)
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | reset r' i' =>
    have hr' := hb'.2 r' i' rfl
    cases R with
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i =>
      simp only [rPhase, rIdx] at hp hi
      obtain rfl : r' = r := Fin.ext (by omega)
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | _ => (try simp only [rPhase] at hp) <;> omega
  | apex i' =>
    cases R with
    | apex i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | claim =>
    cases R with
    | claim => rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | ret i' =>
    cases R with
    | ret i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | cd i' =>
    cases R with
    | cd i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega

/-- `q6 0 0` is the minimum of the order. -/
theorem not_before_q6_zero {R' : ReceiverRole hcode hseed ctx}
    {c : Fin ctx.original.bits.length} {i : Fin (ctx.q6Moves c).length}
    (hc : c.val = 0) (hi : i.val = 0) : ¬ RBefore R' (.q6 c i) := by
  intro h
  (try simp only [RBefore, rPhase, rCol, rIdx, hc, hi, true_and, and_true, true_or, or_true]
          at h) <;> omega

/-- **Every receiver edge is a cover of the source order.** -/
theorem edge_cover {R₀ R : ReceiverRole hcode hseed ctx} (e : ReceiverEdge R₀ R)
    (R' : ReceiverRole hcode hseed ctx) (h : RBefore R' R) : R' = R₀ ∨ RBefore R' R₀ := by
  have hb := rPhase_bound R'
  -- keys equal ⇒ equal
  suffices hk : (rPhase R' = rPhase R₀ ∧ rCol R' = rCol R₀ ∧ rIdx R' = rIdx R₀) ∨
      RBefore R' R₀ by
    rcases hk with ⟨h1, h2, h3⟩ | hk
    · exact Or.inl (key_inj h1 h2 h3)
    · exact Or.inr hk
  cases e with
  | q6 c i j next =>
    ((
        ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                  at h ⊢) <;> omega)))
  | q6Column c d i j column last first =>
    cases R' with
    | q6 c' i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hcc : c'.val = c.val
      · obtain rfl : c' = c := Fin.ext hcc
        have := i'.isLt
        omega
      · omega
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | q6Chain c i j column last first =>
    cases R' with
    | q6 c' i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      have := c'.isLt
      by_cases hcc : c'.val = c.val
      · obtain rfl : c' = c := Fin.ext hcc
        have := i'.isLt
        omega
      · omega
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | chain i j next =>
    cases R' <;> ((
                     ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                               at h ⊢) <;> omega)))
  | chainProbe i row j last zero first =>
    cases R' with
    | chain i' =>
      have := i'.isLt
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | probe row i j next =>
    cases R' with
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | probeReset row reset i j same last first =>
    cases R' with
    | probe r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hrr : r.val = row.val
      · obtain rfl : r = row := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | reset row i j next =>
    cases R' with
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | resetProbe reset row i j next last first =>
    cases R' with
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hrr : r.val = reset.val
      · obtain rfl : r = reset := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | probeApex row i apex terminal last first =>
    cases R' with
    | probe r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      have hr := hb.1 r i' rfl
      by_cases hrr : r.val = row.val
      · obtain rfl : r = row := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | reset r i' =>
      have hr := hb.2 r i' rfl
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | apex i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | apex i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | claim i tip =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | apex i' =>
      have := i'.isLt
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | claimRet i first =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | ret i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | retCd i j last first =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | ret i' =>
      have := i'.isLt
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | cd i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))

/-- The parent registration of a registered receiver role other than `q6 0 0` is a receiver
role of the same context along a `ReceiverEdge`. -/
theorem receiver_parent (T : Tower raw n) (a : history.NonseedOccurrence)
    (ha : history.rank a < n) (R : ReceiverRole hcode hseed ctx)
    (hs : (T.1 a ha).source = .receiver ctx R) :
    (∃ (c : Fin ctx.original.bits.length) (i : Fin (ctx.q6Moves c).length),
      c.val = 0 ∧ i.val = 0 ∧ R = .q6 c i) ∨
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank a)
      (R₀ : ReceiverRole hcode hseed ctx),
      (T.1 p (lt_trans hp ha)).source = .receiver ctx R₀ ∧ ReceiverEdge R₀ R := by
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · left
    rw [hs] at hinit
    cases R with
    | q6 c i =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := hinit
      exact ⟨c, i, hc, hi, rfl⟩
    | _ => exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | receiver _ before _ edge => exact Or.inr ⟨p, hp, before, hps, edge⟩
    | outgoingReceiver before _ column index target last gate firstColumn first =>
      exact Or.inl ⟨column, index, firstColumn, first, rfl⟩

/-- **Receiver PathAnc.** Every role earlier than a registered role of the same receiver
context is registered. -/
theorem receiver_pathAnc_aux (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (R : ReceiverRole hcode hseed ctx), (T.1 a ha).source = .receiver ctx R →
      ∀ R' : ReceiverRole hcode hseed ctx, RBefore R' R → Reg T (.receiver ctx R') := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk R hs R' hR'
  rcases receiver_parent T a ha R hs with ⟨c, i, hc, hi, rfl⟩ | ⟨p, hp, R₀, hp0, edge⟩
  · exact (not_before_q6_zero hc hi hR').elim
  · rcases edge_cover edge R' hR' with rfl | hlt
    · exact ⟨p, _, hp0⟩
    · exact ih (history.rank p) (hk ▸ hp) p _ rfl R₀ hp0 R' hlt

theorem receiver_pathAnc (T : Tower raw n) (a : history.NonseedOccurrence)
    (ha : history.rank a < n) (R : ReceiverRole hcode hseed ctx)
    (hs : (T.1 a ha).source = .receiver ctx R)
    (R' : ReceiverRole hcode hseed ctx) (hR' : RBefore R' R) : Reg T (.receiver ctx R') :=
  receiver_pathAnc_aux T _ a ha rfl R hs R' hR'

/-- **Entry PathAnc.** For the next occurrence `c` (rank `n`, not yet in the tower) with a
receiver registration and its `EdgeData`, every role earlier than its role is the source of a
registration strictly earlier than `c` (the unfolded `SeenBefore (prevOf T c hc)`). -/
theorem entry_receiver_seen (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg) (R : ReceiverRole hcode hseed ctx)
    (hreg : reg.source = .receiver ctx R) (R' : ReceiverRole hcode hseed ctx)
    (hR' : RBefore R' R) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      (prevOf T c hc a ha).source = .receiver ctx R' := by
  obtain ⟨-, hseedC, hbirthC⟩ := hedge
  cases href : (raw.parent c).atom.ref with
  | seed x =>
    have hinit := hseedC x href
    rw [hreg] at hinit
    cases R with
    | q6 col i =>
      obtain ⟨-, -, -, -, -, -, -, -, hcol, hi⟩ := hinit
      exact (not_before_q6_zero hcol hi hR').elim
    | _ => exact (hinit : False).elim
  | birth m =>
    obtain ⟨p, hp, -, he⟩ := hbirthC m href
    rw [hreg] at he
    generalize hps : (prevOf T c hc p hp).source = ps at he
    cases he with
    | receiver _ before _ edge =>
      rcases edge_cover edge R' hR' with rfl | hlt
      · exact ⟨p, hp, hps⟩
      · exact seen_of_reg T c hc (receiver_pathAnc T p (hc ▸ hp) before hps R' hlt)
    | outgoingReceiver before _ column index target last gate firstColumn first =>
      exact (not_before_q6_zero firstColumn first hR').elim

end Receiver

end

end Tile.Construction.Tower.EntryAncestry



end

-- source: Tile.Construction.Intake.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.ProbeTailLawU (refP5)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem height_val (c : ReceiverContext code) : Tile.Construction.Probe.Word.val c.fields.ds =
    c.height := by
  rw [c.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
  show _ = receiverHeight _
  rw [receiverHeight_eq]

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

end

end Tile.Construction.Intake.Sites



end

-- source: Tile.Construction.Passes.Cbp.MaterialStep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.MaterialStep

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem stage_dispatch (r : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    stage (code := code) (hcode := hcode) (hseed := hseed) (.dispatch r) =
        some (dStage r.source) := by
  rcases r with ⟨ref, parent, source, index, choice, ce⟩
  cases source <;> rfl

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Cbp.MaterialStep



end

-- source: Tile.Construction.Passes.Cbp.NonzeroCbpParentCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpParentCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- A join into column zero of a CBP phase is a whole-phase seam.
The intra-pass cbpNext constructor cannot enter column zero. -/
theorem cbp_first_join_precedes {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.cbpStation root phase column trace)) :
    DispatchPrecedes root (.cbp phase) source := by
  cases join with
  | cbpNext root phase c d before after step control written =>
    omega
  | cbpPhase root previous current exit key step output c first after =>
    exact ⟨rfl, step.symm⟩

/-- The literal graph of a first-column, first-index CBP occurrence
selects its preceding phase, not just a same-root source. -/
theorem cbp_entry_precedes {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    DispatchPrecedes root (.cbp phase) before.source := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · apply cbp_first_join_precedes root phase column trace firstColumn
    rw [piece] at join
    exact join
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

/-- The entry's predecessor is exactly the ordinary strip parent need.
The station-origin identity is the existing source zero-column lemma. -/
theorem cbp_entry_parent_position (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    after.predecessorPosition =
      (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  unfold Dispatch.Occurrence.predecessorPosition Dispatch.Occurrence.predecessorLocal
  rw [dif_pos firstIndex]
  change after.source.frame.place after.source.producer = _
  rw [piece]
  change (root.phaseFrame phase.val).place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin root.side
          (root.phaseParity phase.val)
        (root.phaseWord phase.val).bits.length column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) = _
  rw [firstColumn, Tile.Construction.Tower.PredCell.cbpStationOrigin_zero]
  congr 1
  funext axis
  simp [Position.translate]

/-- A source edge into a nonzero CBP entry must come from dispatch;
SELECT's entry edge is explicitly restricted to phase zero. -/
theorem cbp_nonzero_edge_parent (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (nonzero : phase.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ before : Dispatch.Occurrence, source = .dispatch before ∧
      DispatchPrecedes root (.cbp phase) before.source ∧
      before.position =
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    have samePhase := congrArg (fun s : Dispatch.SourcePiece => match s with
      | .cbpStation _ current _ _ => current.val
      | _ => 0) (oldPiece.symm.trans piece)
    change oldPhase.val = phase.val at samePhase
    exact (nonzero (samePhase.symm.trans zero)).elim
  | dispatch before after successor =>
    exact ⟨before, rfl,
      cbp_entry_precedes root phase column trace piece firstColumn firstIndex successor,
      successor.position.trans
        (cbp_entry_parent_position after root phase column trace piece firstColumn firstIndex)⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- EdgeData identifies the literal earlier registered parent writer.
There is no source selection from an equal tile or position. -/
theorem cbp_nonzero_registered_parent {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (nonzero : phase.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
      (before : Dispatch.Occurrence),
      (prev a ha).source = .dispatch before ∧
      DispatchPrecedes root (.cbp phase) before.source ∧
      before.position =
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨before, hsource, hprevious, hsite⟩ := cbp_nonzero_edge_parent
      (.birth (history.rank c)) (prev parent hp).source after root phase column trace
      piece nonzero firstColumn firstIndex edge
    exact ⟨parent, hp, before, hsource, hprevious, hsite⟩

/-- The genuine nonzero-CBP parent SourceCover, using the actual immediate
parent. dispatchPrevious requires no auxiliary source at this branch. -/
theorem cbp_nonzero_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (nonzero : phase.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover prev (.dispatch root (.cbp phase))
      ⟨.parent,
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩) := by
  obtain ⟨parent, hp, before, hsource, hprevious, hsite⟩ :=
    cbp_nonzero_registered_parent prev reg edgeData after registered
      root phase column trace piece nonzero firstColumn firstIndex
  let recipe : Recipe code hcode hseed (.dispatch root (.cbp phase))
      ⟨.parent,
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ :=
    .dispatchPrevious root (.cbp phase) _ before hprevious hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch before) = some source at hwriter
    cases hwriter
    exact ⟨parent, hp, hsource⟩
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- The parent-tagged member of the unchanged strip is its literal parent
need. This is the checkpoint01 helper with its reported simp-list repair. -/
theorem cbp_strip_parent_eq (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (frame : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame) {need : Need}
    (member : need ∈ strip word frame) (kind : need.kind = .parent) :
    need = ⟨.parent, frame.place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · cases kind
    · rfl

/-- Every actual needs index tagged parent is covered at a nonzero CBP
entry, in exactly the indexed target required by EntryRecipeCover. -/
theorem cbp_nonzero_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (nonzero : phase.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length)
    (kind : ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind = .parent) :
    Nonempty (SourceCover prev (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  have member : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
      needs hcode hseed (.dispatch root (.cbp phase)) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
      strip (root.phaseWord phase.val) (root.phaseFrame phase.val) := by
    simpa only [needs] using member
  rw [cbp_strip_parent_eq _ _ inStrip kind]
  exact cbp_nonzero_parent_cover prev reg edgeData after registered
    root phase column trace piece nonzero firstColumn firstIndex

end

end Tile.Construction.Passes.Cbp.NonzeroCbpParentCover



end

-- source: Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpReturnGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.BtermLiftJ

noncomputable section

theorem first_cap_get :
    (lowerPiece .first)[25]? =
      some (((0, 18, 1) : Pt), RT.role (.lower .first 25)) := by
  rfl

theorem middle_exit_get :
    (lowerPiece .middle)[27]? =
      some (((0, 19, 0) : Pt), RT.role (.lower .middle 27)) := by
  rfl

theorem head_stop_get :
    headPiece[33]? = some (((0, 25, 4) : Pt), RT.role (.head 33)) := by
  rfl

theorem lower_mem_seg {ph : Tile.Construction.Family.SelectKeyedRoute.Phase}
    {a : Pt × RT} (ha : a ∈ lowerPiece ph) : a ∈ segPiece ph := by
  simp only [segPiece, List.mem_append]
  tauto

/-- A specified middle segment occurs in the actual descending segment list. -/
theorem middle_move_mem_segs : ∀ (m k : Nat), 1 ≤ k → k ≤ m →
    ∀ a ∈ segPiece .middle, toMove (sh k) a ∈ segsM m
  | 0, k, hk, hkm, a, ha => by omega
  | m + 1, k, hk, hkm, a, ha => by
      by_cases he : k = m + 1
      · subst k
        exact List.mem_append_left _ (List.mem_map_of_mem ha)
      · exact List.mem_append_right _
          (middle_move_mem_segs m k hk (by omega) a ha)

theorem body_cap_move_mem (m : Nat) :
    toMove (sh (m + 1)) (((0, 18, 1) : Pt), RT.role (.lower .first 25)) ∈ bodyM m := by
  have h := lower_mem_seg (List.mem_of_getElem? first_cap_get)
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))

theorem body_exit_move_mem (m k : Nat) (hk : 1 ≤ k) (hkm : k ≤ m) :
    toMove (sh k) (((0, 19, 0) : Pt), RT.role (.lower .middle 27)) ∈ bodyM m := by
  have h := middle_move_mem_segs m k hk hkm _
    (lower_mem_seg (List.mem_of_getElem? middle_exit_get))
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))

theorem body_stop_move_mem (m : Nat) :
    toMove (sh 0) (((0, 25, 4) : Pt), RT.role (.head 33)) ∈ bodyM m := by
  have h := List.mem_map_of_mem (f := toMove (sh 0))
    (List.mem_of_getElem? head_stop_get)
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))

/-- Literal source-origin arithmetic, with the valid-column bound retained. -/
theorem columnOrigin_eq (length column : Nat) (hcol : column < length) :
    columnOrigin length column = pos (32 * (column : Int)) 0 0 := by
  have hsub : (length - 1 - column : Nat) + column = length - 1 :=
    Nat.sub_add_cancel (by omega)
  have hi : ((length - 1 - column : Nat) : Int) + (column : Int) =
      ((length - 1 : Nat) : Int) := by exact_mod_cast hsub
  funext axis
  fin_cases axis <;>
    simp [columnOrigin, stationOrigin, Position.translate,
      Tile.Construction.Passes.Driver.Driver.origin_apply, Tile.Construction.Passes.Delay.Driver.driver, pos, Matrix.vecHead, Matrix.vecTail] <;> omega

/-- The final exit and cap coincide at this actual return-body cell. -/
theorem body_cap_mem (length : Nat) (hlen : 0 < length) :
    Position.translate (columnOrigin length (length - 1)) (pos 31 18 1) ∈
      (bodyM (length - 1)).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst) (body_cap_move_mem (length - 1))
  have hp :
      (toMove (sh (length - 1 + 1))
        (((0, 18, 1) : Pt), RT.role (.lower .first 25))).1 =
        Position.translate (columnOrigin length (length - 1)) (pos 31 18 1) := by
    rw [columnOrigin_eq length (length - 1) (by omega)]
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, Position.translate, pos, Matrix.vecHead, Matrix.vecTail] <;> ring
  rw [hp] at hm
  exact hm

/-- Every nonfinal exit is written by its actual middle-return lower path. -/
theorem body_nonfinal_exit_mem (length column : Nat) (hcol : column + 1 < length) :
    Position.translate (columnOrigin length column) (pos 31 19 0) ∈
      (bodyM (length - 1)).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst)
    (body_exit_move_mem (length - 1) (column + 1) (by omega) (by omega))
  have hp :
      (toMove (sh (column + 1))
        (((0, 19, 0) : Pt), RT.role (.lower .middle 27))).1 =
        Position.translate (columnOrigin length column) (pos 31 19 0) := by
    rw [columnOrigin_eq length column (by omega)]
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, Position.translate, pos, Matrix.vecHead, Matrix.vecTail] <;> ring
  rw [hp] at hm
  exact hm

/-- The next-pass stop comes from the old return's head path, before its last cell. -/
theorem body_stop_mem (m : Nat) :
    pos (-1) 25 4 ∈ (bodyM m).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst) (body_stop_move_mem m)
  have hp : (toMove (sh 0) (((0, 25, 4) : Pt), RT.role (.head 33))).1 =
      pos (-1) 25 4 := by
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, pos, Matrix.vecHead, Matrix.vecTail]
  rw [hp] at hm
  exact hm

/-- Reusing the actual return list changes tile spelling only, not its positions. -/
theorem returnMoves_cells {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) :
    exit.returnMoves.map Prod.fst = (bodyM (word.bits.length - 1)).map Prod.fst := by
  simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

/-- The existing final-row trace writes exactly its input word length. -/
theorem cbp_output_length {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) :
    exit.output.length = word.bits.length := by
  simp only [Dispatch.CbpExit.output, List.length_append, List.length_singleton]
  rw [exit.trace.path.length, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt exit.column.isLt)]
  exact exit.final

/-- The seam's existing output field identifies the common return-body length. -/
theorem cbpPhase_length (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
      (root.phaseParity previous.val) (root.phaseStart previous.val))
    (output : exit.output = (root.phaseWord current.val).bits) :
    (root.phaseWord current.val).bits.length =
      (root.phaseWord previous.val).bits.length := by
  exact (congrArg List.length output).symm.trans (cbp_output_length exit)

/-- Adjacent source phase frames differ by exactly 17 in local y. -/
theorem cbpPhase_place (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (step : current.val = previous.val + 1) (p : Position 3) :
    (root.phaseFrame current.val).place p =
      (root.phaseFrame previous.val).place
        (Position.translate (pos 0 17 0) p) := by
  simp only [Dispatch.Root.phaseFrame, Tile.Construction.Tower.PredCell.shift_place]
  congr 1
  funext axis
  fin_cases axis <;> simp [step, Position.translate, pos, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Column offsets commute with that local frame shift. -/
theorem cbpPhase_column_place (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (step : current.val = previous.val + 1) (o p : Position 3) :
    (root.phaseFrame current.val).place (Position.translate o p) =
      (root.phaseFrame previous.val).place
        (Position.translate o (Position.translate (pos 0 17 0) p)) := by
  rw [cbpPhase_place root previous current step]
  congr 1
  funext axis
  simp [Position.translate]
  ring

theorem nativeFrame_place_injective (frame : NativeFrame) :
    Function.Injective frame.place :=
  (Position.translate_injective _).comp (QuarterTurn.rotatePosition_injective _)

theorem shift_exit_final :
    Position.translate (pos 0 17 0) (Tile.Construction.Passes.Delay.Driver.exitGuard true) =
      pos 31 18 1 := by
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Tile.Construction.Passes.Delay.Driver.exitGuard]

theorem shift_exit_nonfinal :
    Position.translate (pos 0 17 0) (Tile.Construction.Passes.Delay.Driver.exitGuard false) =
      pos 31 19 0 := by
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Tile.Construction.Passes.Delay.Driver.exitGuard]

theorem shift_cap :
    Position.translate (pos 0 17 0) (pos 31 1 1) = pos 31 18 1 := by
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Tile.Construction.Passes.Delay.Driver.exitGuard]

theorem shift_stop :
    Position.translate (pos 0 17 0) (pos (-1) 8 4) = pos (-1) 25 4 := by
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Tile.Construction.Passes.Delay.Driver.exitGuard]

/-- The current cap, stop, and every exit lie in the actual preceding
CBP return list, framed by its actual previous phase. Each is different
from the return's terminal local cell, so later source-prior descent can
use the completed-return prefix without including the terminal occurrence.
Only fields already carried by `Dispatch.PieceJoin.cbpPhase` are inputs. -/
theorem cbpPhase_return_sites (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
      (root.phaseParity previous.val) (root.phaseStart previous.val))
    (step : current.val = previous.val + 1)
    (output : exit.output = (root.phaseWord current.val).bits) :
    ((root.phaseFrame current.val).place
        (Position.translate
          (columnOrigin (root.phaseWord current.val).bits.length
            ((root.phaseWord current.val).bits.length - 1)) (pos 31 1 1)) ∈
        exit.returnMoves.map (fun m => (root.phaseFrame previous.val).place m.1) ∧
      (root.phaseFrame current.val).place
        (Position.translate
          (columnOrigin (root.phaseWord current.val).bits.length
            ((root.phaseWord current.val).bits.length - 1)) (pos 31 1 1)) ≠
        (root.phaseFrame previous.val).place (pos (-1) 18 0)) ∧
    ((root.phaseFrame current.val).place (pos (-1) 8 4) ∈
        exit.returnMoves.map (fun m => (root.phaseFrame previous.val).place m.1) ∧
      (root.phaseFrame current.val).place (pos (-1) 8 4) ≠
        (root.phaseFrame previous.val).place (pos (-1) 18 0)) ∧
    ∀ column : Fin (root.phaseWord current.val).bits.length,
      (root.phaseFrame current.val).place
          (Position.translate (columnOrigin (root.phaseWord current.val).bits.length column.val)
            (Tile.Construction.Passes.Delay.Driver.exitGuard
              (decide (column.val + 1 = (root.phaseWord current.val).bits.length)))) ∈
          exit.returnMoves.map (fun m => (root.phaseFrame previous.val).place m.1) ∧
        (root.phaseFrame current.val).place
          (Position.translate (columnOrigin (root.phaseWord current.val).bits.length column.val)
            (Tile.Construction.Passes.Delay.Driver.exitGuard
              (decide (column.val + 1 = (root.phaseWord current.val).bits.length)))) ≠
          (root.phaseFrame previous.val).place (pos (-1) 18 0) := by
  have lengthEq := cbpPhase_length root previous current exit output
  have positive : 0 < (root.phaseWord previous.val).bits.length :=
    lt_of_le_of_lt (Nat.zero_le _) exit.column.isLt
  have transfer : ∀ q : Position 3,
      q ∈ (bodyM ((root.phaseWord previous.val).bits.length - 1)).map Prod.fst →
      q ≠ pos (-1) 18 0 → ∀ site : Position 3,
      site = (root.phaseFrame previous.val).place q →
      site ∈ exit.returnMoves.map (fun m => (root.phaseFrame previous.val).place m.1) ∧
      site ≠ (root.phaseFrame previous.val).place (pos (-1) 18 0) := by
    intro q member different site siteEq
    subst site
    constructor
    · rw [← returnMoves_cells exit] at member
      obtain ⟨m, hm, hq⟩ := List.mem_map.mp member
      exact List.mem_map.mpr
        ⟨m, hm, congrArg (root.phaseFrame previous.val).place hq⟩
    · intro he
      exact different (nativeFrame_place_injective (root.phaseFrame previous.val) he)
  refine ⟨?_, ?_, ?_⟩
  · refine transfer (Position.translate
      (columnOrigin (root.phaseWord previous.val).bits.length
        ((root.phaseWord previous.val).bits.length - 1)) (pos 31 18 1)) ?_ ?_ _ ?_
    · exact body_cap_mem _ positive
    · intro he
      rw [columnOrigin_eq _ _ (by omega)] at he
      have hz := congrFun he 2
      simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail] at hz
    · rw [lengthEq, cbpPhase_column_place root previous current step, shift_cap]
  · refine transfer (pos (-1) 25 4) ?_ ?_ _ ?_
    · exact body_stop_mem _
    · intro he
      have hz := congrFun he 2
      simp [pos, Matrix.vecHead, Matrix.vecTail] at hz
    · rw [cbpPhase_place root previous current step, shift_stop]
  · intro column
    have hcolumn : column.val < (root.phaseWord previous.val).bits.length := by
      rw [← lengthEq]
      exact column.isLt
    by_cases hfinal : column.val + 1 = (root.phaseWord previous.val).bits.length
    · have hcolumnEq : column.val = (root.phaseWord previous.val).bits.length - 1 := by omega
      refine transfer (Position.translate
        (columnOrigin (root.phaseWord previous.val).bits.length
          ((root.phaseWord previous.val).bits.length - 1)) (pos 31 18 1)) ?_ ?_ _ ?_
      · exact body_cap_mem _ positive
      · intro he
        rw [columnOrigin_eq _ _ (by omega)] at he
        have hz := congrFun he 2
        simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail] at hz
      · simp only [lengthEq, hfinal, decide_true]
        rw [cbpPhase_column_place root previous current step, shift_exit_final, hcolumnEq]
    · refine transfer (Position.translate
        (columnOrigin (root.phaseWord previous.val).bits.length column.val)
          (pos 31 19 0)) ?_ ?_ _ ?_
      · exact body_nonfinal_exit_mem _ _ (by omega)
      · intro he
        rw [columnOrigin_eq _ _ hcolumn] at he
        have hy := congrFun he 1
        simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail] at hy
      · simp only [lengthEq, hfinal, decide_false]
        rw [cbpPhase_column_place root previous current step, shift_exit_nonfinal]

/-- Exact membership interface for the unchanged source strip. The `kind`
argument only selects the already-present exit/cap/stop constructors. -/
theorem cbpPhase_return_strip_mem (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
      (root.phaseParity previous.val) (root.phaseStart previous.val))
    (step : current.val = previous.val + 1)
    (output : exit.output = (root.phaseWord current.val).bits)
    (need : Need)
    (member : need ∈ strip (root.phaseWord current.val) (root.phaseFrame current.val))
    (kind : match need.kind with | .exit _ _ | .cap | .stop => True | _ => False) :
    need.position ∈
        exit.returnMoves.map (fun m => (root.phaseFrame previous.val).place m.1) ∧
      need.position ≠ (root.phaseFrame previous.val).place (pos (-1) 18 0) := by
  have sites := cbpPhase_return_sites root previous current exit step output
  simp only [strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact kind.elim
    · exact sites.2.2 column
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact sites.1
    · exact sites.2.1
    · exact kind.elim

/-- Membership-only adapter for source descent and `SourceCover` assembly. -/
theorem cbpPhase_return_need_mem (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
      (root.phaseParity previous.val) (root.phaseStart previous.val))
    (step : current.val = previous.val + 1)
    (output : exit.output = (root.phaseWord current.val).bits)
    (need : Need)
    (member : need ∈ strip (root.phaseWord current.val) (root.phaseFrame current.val))
    (kind : match need.kind with | .exit _ _ | .cap | .stop => True | _ => False) :
    need.position ∈
      exit.returnMoves.map (fun m => (root.phaseFrame previous.val).place m.1) :=
  (cbpPhase_return_strip_mem root previous current exit step output need member kind).1

end

end Tile.Construction.Passes.Cbp.NonzeroCbpReturnGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.BlockedOccupied Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The first-column join retains the actual previous phase and output,
not merely the weaker DispatchPrecedes classification. -/
theorem cbp_first_join_return {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord current.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits column)
    (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.cbpStation root current column trace)) :
    ∃ (previous : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
        (root.phaseParity previous.val) (root.phaseStart previous.val))
      (key : exit.key = root.phaseKey previous.val),
      source = .cbpReturn root previous exit key ∧
      current.val = previous.val + 1 ∧
      exit.output = (root.phaseWord current.val).bits := by
  cases join with
  | cbpNext root phase c d before after step control written => omega
  | cbpPhase root previous current exit key step output c first after =>
    exact ⟨previous, exit, key, rfl, step, output⟩

/-- A first CBP occurrence's actual dispatch predecessor is completed.
The seam output equation is retained from PieceJoin.cbpPhase. -/
theorem cbp_entry_completed_return {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord current.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits column)
    (piece : after.source = .cbpStation root current column trace)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    ∃ (previous : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
        (root.phaseParity previous.val) (root.phaseStart previous.val))
      (key : exit.key = root.phaseKey previous.val),
      before.source = .cbpReturn root previous exit key ∧
      before.index.val + 1 = before.source.moves.length ∧
      current.val = previous.val + 1 ∧
      exit.output = (root.phaseWord current.val).bits := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    obtain ⟨previous, exit, key, hsource, hstep, houtput⟩ :=
      cbp_first_join_return root current column trace firstColumn join
    exact ⟨previous, exit, key, hsource, last, hstep, houtput⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

/-- A nonzero phase excludes the sole SELECT-to-dispatch edge. -/
theorem cbp_nonzero_edge_return (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord current.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits column)
    (piece : after.source = .cbpStation root current column trace)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ (before : Dispatch.Occurrence) (previous : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
        (root.phaseParity previous.val) (root.phaseStart previous.val))
      (key : exit.key = root.phaseKey previous.val),
      source = .dispatch before ∧ before.source = .cbpReturn root previous exit key ∧
      before.index.val + 1 = before.source.moves.length ∧
      current.val = previous.val + 1 ∧
      exit.output = (root.phaseWord current.val).bits := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    have samePhase := congrArg (fun s : Dispatch.SourcePiece => match s with
      | .cbpStation _ p _ _ => p.val
      | _ => 0) (oldPiece.symm.trans piece)
    change oldPhase.val = current.val at samePhase
    exact (nonzero (samePhase.symm.trans zero)).elim
  | dispatch before after successor =>
    obtain ⟨previous, exit, key, hsource, hlast, hstep, houtput⟩ :=
      cbp_entry_completed_return root current column trace piece firstColumn firstIndex successor
    exact ⟨before, previous, exit, key, rfl, hsource, hlast, hstep, houtput⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The literal earlier registered completed return that writes the next
strip. Every datum is obtained from the actual EdgeData, including output. -/
theorem nonzero_cbp_completed_predecessor {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord current.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits column)
    (piece : after.source = .cbpStation root current column trace)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (terminal : history.NonseedOccurrence) (ht : history.rank terminal < history.rank c)
      (final : Dispatch.Occurrence) (previous : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
        (root.phaseParity previous.val) (root.phaseStart previous.val))
      (key : exit.key = root.phaseKey previous.val),
      (prev terminal ht).source = .dispatch final ∧
      final.source = .cbpReturn root previous exit key ∧
      final.index.val + 1 = final.source.moves.length ∧
      current.val = previous.val + 1 ∧
      exit.output = (root.phaseWord current.val).bits := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨final, previous, exit, key, hreg, hsource, hlast, hstep, houtput⟩ :=
      cbp_nonzero_edge_return (.birth (history.rank c)) (prev parent hp).source after
        root current column trace piece nonzero firstColumn firstIndex edge
    exact ⟨parent, hp, final, previous, exit, key, hreg, hsource, hlast, hstep, houtput⟩

/-- A nonempty prior of a CBP return can only cross a serial dispatch
edge. Pending targets are stations; joins and branches start at index zero. -/
theorem cbpReturn_prior_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (piece : after.source = .cbpReturn root phase exit key)
    (q : Position 3)
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
      (hseed := hseed) after).prior)
    (edge : Dispatch.SourceSuccessor before after) : before.source = after.source := by
  change q ∈ (after.source.moves.take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact source
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [first] at hq
    exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

/-- A prior cell of an actual registered CBP return has an actual
strictly earlier writer in that exact same return source piece. -/
theorem dispatch_return_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
        (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
          (root.phaseParity phase.val) (root.phaseStart phase.val))
        (key : exit.key = root.phaseKey phase.val),
        final.source = .cbpReturn root phase exit key →
        ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
            (hseed := hseed) final).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (writer : Dispatch.Occurrence),
            history.rank a < history.rank terminal ∧
            (T.1 a ha).source = .dispatch writer ∧
            writer.source = .cbpReturn root phase exit key ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root phase exit key hpiece q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        have hsame := cbpReturn_prior_source root phase exit key hpiece q hq successor
        have hbefore := hsame.trans hpiece
        rcases dispatch_prior_step successor hq with hprior | hsite
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hposition⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root phase exit key hbefore q hprior
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hposition⟩
        · exact ⟨parent, hpN, before, hp, hparent, hbefore, hsite.symm⟩

/-- Every listed point of the completed actual return has a literal
registered writer in that same return, no later than the terminal.
The current point is allowed, so no extra endpoint-separation fact is needed. -/
theorem completed_dispatch_return_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (piece : final.source = .cbpReturn root phase exit key)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = .cbpReturn root phase exit key ∧ writer.position = q := by
  have hprefix : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt hprefix with hprior | hcurrent
  · obtain ⟨a, ha, writer, hlt, hreg, hsource, hsite⟩ :=
      dispatch_return_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root phase exit key piece q hprior
    exact ⟨a, ha, writer, hlt.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, le_rfl, registered, piece, hcurrent.symm⟩

end

end Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Genuine exit/cap/stop SourceCover at the actual nonzero CBP entry.
The seam and completed predecessor come from this registration's EdgeData;
the writer comes from literal tower descent in that same actual return. -/
theorem nonzero_cbp_return_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord current.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits column)
    (piece : after.source = .cbpStation root current column trace)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root (.cbp current)))
    (kind : match need.kind with | .exit _ _ | .cap | .stop => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp current)) need) := by
  obtain ⟨terminal, ht, final, previous, exit, key,
      hregistered, hpiece, hlast, hstep, houtput⟩ :=
    nonzero_cbp_completed_predecessor (prevOf T c hc) reg edgeData after registered
      root current column trace piece nonzero firstColumn firstIndex
  have inStrip : need ∈ strip (root.phaseWord current.val) (root.phaseFrame current.val) := by
    simpa only [needs] using member
  have atReturn := Tile.Construction.Passes.Cbp.NonzeroCbpReturnGeometry.cbpPhase_return_need_mem
    root previous current exit hstep houtput need inStrip kind
  have listed : need.position ∈ final.source.moves.map
      (fun m => final.frame.place m.1) := by
    change need.position ∈ final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact atReturn
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_dispatch_return_writer T terminal (hc ▸ ht) final hregistered
      root previous exit key hpiece hlast need.position listed
  have ha : history.rank a < history.rank c := lt_of_le_of_lt hle ht
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root (.cbp current) writer.source := by
    rw [hsource]
    exact ⟨rfl, hstep.symm⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.cbp current)) need :=
    .dispatchPrevious root (.cbp current) need writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- Every actual exit/cap/stop index is covered at the exact unchanged
`needs.get i` target used by EntryRecipeCover. The Kind test selects branches
of the existing needs list and introduces no writer or geometry assumption. -/
theorem nonzero_cbp_return_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord current.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits column)
    (piece : after.source = .cbpStation root current column trace)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp current))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.cbp current))).get i).kind with
      | .exit _ _ | .cap | .stop => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp current))
      ((needs hcode hseed (.dispatch root (.cbp current))).get i)) := by
  exact nonzero_cbp_return_mem_cover T c hc reg edgeData after registered
    root current column trace piece nonzero firstColumn firstIndex _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

end

end Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover



end

-- source: Tile.Construction.Passes.Fup.FanStopCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.HeadStopGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

/-- The source offset recursion commutes with one additional generation.
This is induction on the existing definition, without table unfolding. -/
theorem ofsAt_succ (u : Position 3) (n : Nat) :
    Tile.Construction.Passes.Fup.Stage.ofsAt u (n + 1) =
      Position.translate Tile.Construction.Passes.Fup.Seam.V
          (Tile.Construction.Passes.Fup.Stage.ofsAt u n) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
      change Tile.Construction.Passes.Fup.Stage.ofsAt (Position.translate
          Tile.Construction.Passes.Fup.Seam.V u)
          (n + 1) =
        Position.translate Tile.Construction.Passes.Fup.Seam.V
          (Tile.Construction.Passes.Fup.Stage.ofsAt (Position.translate
              Tile.Construction.Passes.Fup.Seam.V u) n)
      exact ih _

theorem generation_place_succ (frame : NativeFrame) (n : Nat)
    (p : Position 3) :
    (frame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 (n + 1))).place p =
      (frame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 n)).place
        (Position.translate Tile.Construction.Passes.Fup.Seam.V p) := by
  rw [ofsAt_succ]
  simp only [Tile.Construction.Tower.PredCell.shift_place, Position.translate]
  congr 1
  abel

/-- Exact consecutive-pass frame transport, for any local position. -/
theorem fup_place_from_previous (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1)
    (p : Position 3) :
    (root.fupFrame current).place p =
      (root.fupFrame previous).place
        (Position.translate (pos 0 17 7) p) := by
  change (root.fupFirstFrame.shift
      (Tile.Construction.Passes.Fup.Stage.ofsAt 0 current.val)).place p = _
  rw [step]
  exact generation_place_succ root.fupFirstFrame previous.val p

/-- FAN is generation nine of the same offset recursion. -/
theorem fan_place_from_previous (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8) (p : Position 3) :
    root.fanFrame.place p =
      (root.fupFrame previous).place
        (Position.translate (pos 0 17 7) p) := by
  change (root.fupFirstFrame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 9)).place p =
    (root.fupFirstFrame.shift
      (Tile.Construction.Passes.Fup.Stage.ofsAt 0 previous.val)).place
        (Position.translate (pos 0 17 7) p)
  rw [last]
  exact generation_place_succ root.fupFirstFrame 8 p

theorem shift_stop :
    Position.translate (pos 0 17 7) (pos (-1) 8 4) = pos (-1) 25 11 := by
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

/-- The actual decoded, label-rendered FUP head contains the next
generation's stop. Label spelling changes no entry's lattice position. -/
theorem fupHead_stop_local_mem (root : Dispatch.Root) (previous : Fin 9) :
    pos (-1) 25 11 ∈
      (Dispatch.SourcePiece.fupHead root previous).moves.map Prod.fst := by
  obtain ⟨entry, member, cell⟩ :=
    Tile.Construction.Passes.Fup.SeamTables.headGuard_placed previous (root.fupParity previous)
  change entry.cell = ((-1 : Int), (25 : Int), (11 : Int)) at cell
  change pos (-1) 25 11 ∈
    (Dispatch.fupMoves root.side 0
      (Tile.Construction.Passes.Fup.RouteTables.headTable previous (root.fupParity previous))).map
        Prod.fst
  refine List.mem_map.mpr ⟨
    (Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).1,
      Dispatch.fupTile root.side (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).2),
    List.mem_map.mpr ⟨entry, member, rfl⟩, ?_⟩
  change Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.cellPos entry.cell) = _
  rw [cell]
  funext axis
  fin_cases axis <;> rfl

theorem fupHead_stop_mem (root : Dispatch.Root) (previous : Fin 9) :
    (root.fupFrame previous).place (pos (-1) 25 11) ∈
      (Dispatch.SourcePiece.fupHead root previous).moves.map
        (fun m => (root.fupFrame previous).place m.1) := by
  obtain ⟨move, member, point⟩ :=
    List.mem_map.mp (fupHead_stop_local_mem root previous)
  exact List.mem_map.mpr
    ⟨move, member, congrArg (root.fupFrame previous).place point⟩

/-- Literal membership needed by every later FUP entry stop. The only
relation supplied is the actual consecutive-pass index equation. -/
theorem fup_stop_head_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1) :
    (root.fupFrame current).place (pos (-1) 8 4) ∈
      (Dispatch.SourcePiece.fupHead root previous).moves.map
        (fun m => (root.fupFrame previous).place m.1) := by
  rw [fup_place_from_previous root previous current step, shift_stop]
  exact fupHead_stop_mem root previous

/-- Literal membership needed by the FAN entry stop, in the actual
head of FUP pass eight. No FAN completion or producer premise is used. -/
theorem fan_stop_head_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8) :
    root.fanFrame.place (pos (-1) 8 4) ∈
      (Dispatch.SourcePiece.fupHead root previous).moves.map
        (fun m => (root.fupFrame previous).place m.1) := by
  rw [fan_place_from_previous root previous last, shift_stop]
  exact fupHead_stop_mem root previous

end

end Tile.Construction.Passes.Fup.HeadStopGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanStopCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.BlockedOccupied

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem fup_first_join_head {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (nonzero : current.val ≠ 0) (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.fupStation root current column)) :
    ∃ previous : Fin 9, source = .fupHead root previous ∧
      current.val = previous.val + 1 := by
  cases join with
  | cbpFup root phase last exit key output c first => exact (nonzero rfl).elim
  | fupNext root pass c d step => omega
  | fupPass root previous current step c first => exact ⟨previous, rfl, step⟩

theorem fan_first_join_head {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.fanStation root column)) :
    ∃ previous : Fin 9, source = .fupHead root previous ∧ previous.val = 8 := by
  cases join with
  | fupFan root previous last c first => exact ⟨previous, rfl, last⟩
  | fanNext root c d step => omega

theorem fup_entry_completed_head {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    ∃ previous : Fin 9, before.source = .fupHead root previous ∧
      before.index.val + 1 = before.source.moves.length ∧
      current.val = previous.val + 1 := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    obtain ⟨previous, hsource, hstep⟩ :=
      fup_first_join_head root current column nonzero firstColumn join
    exact ⟨previous, hsource, last, hstep⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fan_entry_completed_head {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    ∃ previous : Fin 9, before.source = .fupHead root previous ∧
      before.index.val + 1 = before.source.moves.length ∧ previous.val = 8 := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    obtain ⟨previous, hsource, hlast⟩ := fan_first_join_head root column firstColumn join
    exact ⟨previous, hsource, last, hlast⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fup_edge_completed_head (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ (before : Dispatch.Occurrence) (previous : Fin 9),
      source = .dispatch before ∧ before.source = .fupHead root previous ∧
      before.index.val + 1 = before.source.moves.length ∧
      current.val = previous.val + 1 := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    rw [piece] at oldPiece
    cases oldPiece
  | dispatch before after successor =>
    obtain ⟨previous, hsource, hlast, hstep⟩ :=
      fup_entry_completed_head root current column piece nonzero firstColumn firstIndex successor
    exact ⟨before, previous, rfl, hsource, hlast, hstep⟩

theorem fan_edge_completed_head (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ (before : Dispatch.Occurrence) (previous : Fin 9),
      source = .dispatch before ∧ before.source = .fupHead root previous ∧
      before.index.val + 1 = before.source.moves.length ∧ previous.val = 8 := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    rw [piece] at oldPiece
    cases oldPiece
  | dispatch before after successor =>
    obtain ⟨previous, hsource, hlast, hpass⟩ :=
      fan_entry_completed_head root column piece firstColumn firstIndex successor
    exact ⟨before, previous, rfl, hsource, hlast, hpass⟩

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem fup_completed_head_predecessor {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (terminal : history.NonseedOccurrence) (ht : history.rank terminal < history.rank c)
      (final : Dispatch.Occurrence) (previous : Fin 9),
      (prev terminal ht).source = .dispatch final ∧
      final.source = .fupHead root previous ∧
      final.index.val + 1 = final.source.moves.length ∧
      current.val = previous.val + 1 := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨final, previous, hreg, hsource, hlast, hstep⟩ :=
      fup_edge_completed_head (.birth (history.rank c)) (prev parent hp).source after
        root current column piece nonzero firstColumn firstIndex edge
    exact ⟨parent, hp, final, previous, hreg, hsource, hlast, hstep⟩

theorem fan_completed_head_predecessor {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (terminal : history.NonseedOccurrence) (ht : history.rank terminal < history.rank c)
      (final : Dispatch.Occurrence) (previous : Fin 9),
      (prev terminal ht).source = .dispatch final ∧
      final.source = .fupHead root previous ∧
      final.index.val + 1 = final.source.moves.length ∧ previous.val = 8 := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨final, previous, hreg, hsource, hlast, hpass⟩ :=
      fan_edge_completed_head (.birth (history.rank c)) (prev parent hp).source after
        root column piece firstColumn firstIndex edge
    exact ⟨parent, hp, final, previous, hreg, hsource, hlast, hpass⟩

end

end Tile.Construction.Passes.Fup.FanStopCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanStopCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.BlockedOccupied

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A nonempty prior within a FUP head can only descend through a serial
edge in that exact same source. Pending refinements only target CBP stations. -/
theorem fupHead_prior_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (piece : after.source = .fupHead root pass)
    (q : Position 3)
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
      (hseed := hseed) after).prior)
    (edge : Dispatch.SourceSuccessor before after) : before.source = after.source := by
  change q ∈ (after.source.moves.take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact source
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [first] at hq
    exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

/-- Literal earlier writer in the exact registered FUP head, obtained by
strong rank descent through existing Tower EdgeData and dispatch_prior_step. -/
theorem fupHead_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9),
        final.source = .fupHead root pass →
        ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
            (hseed := hseed) final).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (writer : Dispatch.Occurrence),
            history.rank a < history.rank terminal ∧
            (T.1 a ha).source = .dispatch writer ∧
            writer.source = .fupHead root pass ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass hpiece q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        have hsame := fupHead_prior_source root pass hpiece q hq successor
        have hbefore := hsame.trans hpiece
        rcases dispatch_prior_step successor hq with hprior | hsite
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hposition⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass hbefore q hprior
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hposition⟩
        · exact ⟨parent, hpN, before, hp, hparent, hbefore, hsite.symm⟩

/-- Every listed cell of the actual completed head has a registered writer
in that same head no later than its terminal. No assumed presence is used
by the final entry adapters: their listed-cell proof comes from the source. -/
theorem completed_fupHead_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (pass : Fin 9)
    (piece : final.source = .fupHead root pass)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = .fupHead root pass ∧ writer.position = q := by
  have hprefix : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt hprefix with hprior | hcurrent
  · obtain ⟨a, ha, writer, hlt, hreg, hsource, hsite⟩ :=
      fupHead_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root pass piece q hprior
    exact ⟨a, ha, writer, hlt.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, le_rfl, registered, piece, hcurrent.symm⟩

end

end Tile.Construction.Passes.Fup.FanStopCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanStopCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem fup_stop_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ⟨.stop, (root.fupFrame current).place (pos (-1) 8 4)⟩) := by
  obtain ⟨terminal, ht, final, previous, hregistered, hpiece, hlast, hstep⟩ :=
    fup_completed_head_predecessor (prevOf T c hc) reg edgeData after registered
      root current column piece nonzero firstColumn firstIndex
  have listed : (root.fupFrame current).place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.frame.place m.1) := by
    change (root.fupFrame current).place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact Tile.Construction.Passes.Fup.HeadStopGeometry.fup_stop_head_mem root previous current
        hstep
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupHead_writer T terminal (hc ▸ ht) final hregistered
      root previous hpiece hlast ((root.fupFrame current).place (pos (-1) 8 4)) listed
  have ha : history.rank a < history.rank c := lt_of_le_of_lt hle ht
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root (.fup current) writer.source := by
    rw [hsource]
    exact ⟨rfl, hstep.symm⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.fup current))
      ⟨.stop, (root.fupFrame current).place (pos (-1) 8 4)⟩ :=
    .dispatchPrevious root (.fup current) _ writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

theorem fan_stop_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ⟨.stop, root.fanFrame.place (pos (-1) 8 4)⟩) := by
  obtain ⟨terminal, ht, final, previous, hregistered, hpiece, hlast, hpass⟩ :=
    fan_completed_head_predecessor (prevOf T c hc) reg edgeData after registered
      root column piece firstColumn firstIndex
  have listed : root.fanFrame.place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.frame.place m.1) := by
    change root.fanFrame.place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact Tile.Construction.Passes.Fup.HeadStopGeometry.fan_stop_head_mem root previous hpass
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupHead_writer T terminal (hc ▸ ht) final hregistered
      root previous hpiece hlast (root.fanFrame.place (pos (-1) 8 4)) listed
  have ha : history.rank a < history.rank c := lt_of_le_of_lt hle ht
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root .fan writer.source := by
    rw [hsource]
    exact ⟨rfl, hpass⟩
  let recipe : Recipe code hcode hseed (.dispatch root .fan)
      ⟨.stop, root.fanFrame.place (pos (-1) 8 4)⟩ :=
    .dispatchPrevious root .fan _ writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

theorem strip_stop_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (kind : need.kind = .stop) :
    need = ⟨.stop, frame.place (pos (-1) 8 4)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · rfl
    · cases kind

/-- Exact indexed stop branch for all later FUP passes, retaining the
actual immediately preceding pass rather than a same-root source guess. -/
theorem fup_stop_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup current))).length)
    (kind : ((needs hcode hseed (.dispatch root (.fup current))).get i).kind = .stop) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ((needs hcode hseed (.dispatch root (.fup current))).get i)) := by
  have member : (needs hcode hseed (.dispatch root (.fup current))).get i ∈
      needs hcode hseed (.dispatch root (.fup current)) := List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root (.fup current))).get i ∈
      strip (root.fupWord current) (root.fupFrame current) := by
    simpa only [needs] using member
  rw [strip_stop_eq _ _ inStrip kind]
  exact fup_stop_cover T c hc reg edgeData after registered
    root current column piece nonzero firstColumn firstIndex

/-- Exact indexed FAN stop branch from the actual completed FUP pass 8. -/
theorem fan_stop_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length)
    (kind : ((needs hcode hseed (.dispatch root .fan)).get i).kind = .stop) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  have member : (needs hcode hseed (.dispatch root .fan)).get i ∈
      needs hcode hseed (.dispatch root .fan) := List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root .fan)).get i ∈
      strip root.fanWord root.fanFrame := by
    simpa only [needs] using member
  rw [strip_stop_eq _ _ inStrip kind]
  exact fan_stop_cover T c hc reg edgeData after registered
    root column piece firstColumn firstIndex

end

end Tile.Construction.Passes.Fup.FanStopCover



end

-- source: Tile.Construction.Select.SeamReification
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamReification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

open Tile.Checker.TreeStock (pos)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2}

/-- The suffix-indexed station origin rebases the first station to `0`. -/
theorem stationOrigin_zero {L : Type} (driver : Tile.Construction.Passes.Driver.Driver 3 L)
    (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin driver len 0 = 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [Nat.sub_zero]
  funext i
  simp [Position.translate]

end

end Tile.Construction.Select.SeamReification



end

-- source: Tile.Construction.Passes.Fup.ZeroStopCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ZeroStopGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.BtermLiftJ

noncomputable section

/-- Exact source head-path slot, copied from accepted cp06. This reduces
the fixed source polyline and its role index, not a generated stock table. -/
theorem head_stop_get :
    headPiece[33]? = some (((0, 25, 4) : Pt), RT.role (.head 33)) := by
  rfl

theorem body_stop_move_mem (m : Nat) :
    toMove (sh 0) (((0, 25, 4) : Pt), RT.role (.head 33)) ∈ bodyM m := by
  have h := List.mem_map_of_mem (f := toMove (sh 0))
    (List.mem_of_getElem? head_stop_get)
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))

theorem body_stop_mem (m : Nat) :
    pos (-1) 25 4 ∈ (bodyM m).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst) (body_stop_move_mem m)
  have hp : (toMove (sh 0) (((0, 25, 4) : Pt), RT.role (.head 33))).1 =
      pos (-1) 25 4 := by
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, pos, Matrix.vecHead, Matrix.vecTail]
  rw [hp] at hm
  exact hm

theorem returnMoves_cells {word : WordVersion} {side : Fin 4}
    {odd : Bool} {start : Nat} (exit : Dispatch.CbpExit word side odd start) :
    exit.returnMoves.map Prod.fst = (bodyM (word.bits.length - 1)).map Prod.fst := by
  simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

/-- The actual FUP.0 frame is one local y-step of 17 beyond the final CBP
frame. Only the existing cbpFup seam's last-phase field is needed. -/
theorem fupZero_place_from_last_cbp (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (lastPhase : phase.val = root.content.n)
    (p : Position 3) :
    (root.fupFrame 0).place p =
      (root.phaseFrame phase.val).place (Position.translate (pos 0 17 0) p) := by
  have zeroOffset : Tile.Construction.Passes.Fup.Stage.ofsAt 0 0 = 0 := by
    rfl
  have firstFrame : (root.fupFrame 0).place p = root.fupFirstFrame.place p := by
    change (root.fupFirstFrame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 0)).place p = _
    rw [zeroOffset, Tile.Construction.Tower.PredCell.shift_place, zero_add]
  rw [firstFrame]
  simp only [Dispatch.Root.fupFirstFrame, Dispatch.Root.phaseFrame,
    Tile.Construction.Tower.PredCell.shift_place]
  congr 1
  funext axis
  fin_cases axis <;>
    simp [lastPhase, Position.translate, pos, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem shift_stop :
    Position.translate (pos 0 17 0) (pos (-1) 8 4) = pos (-1) 25 4 := by
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

/-- Literal membership in the existing CBP return, together with separation
from the return's terminal cell. Tile spelling changes no cell positions. -/
theorem fupZero_stop_return_sites (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (lastPhase : phase.val = root.content.n) :
    (root.fupFrame 0).place (pos (-1) 8 4) ∈
        exit.returnMoves.map (fun m => (root.phaseFrame phase.val).place m.1) ∧
      (root.fupFrame 0).place (pos (-1) 8 4) ≠
        (root.phaseFrame phase.val).place (pos (-1) 18 0) := by
  have localMember : pos (-1) 25 4 ∈ exit.returnMoves.map Prod.fst := by
    rw [returnMoves_cells]
    exact body_stop_mem _
  have site : (root.fupFrame 0).place (pos (-1) 8 4) =
      (root.phaseFrame phase.val).place (pos (-1) 25 4) := by
    rw [fupZero_place_from_last_cbp root phase lastPhase, shift_stop]
  rw [site]
  constructor
  · obtain ⟨m, hm, point⟩ := List.mem_map.mp localMember
    exact List.mem_map.mpr
      ⟨m, hm, congrArg (root.phaseFrame phase.val).place point⟩
  · intro equal
    have injective : Function.Injective (root.phaseFrame phase.val).place :=
      (Position.translate_injective _).comp (QuarterTurn.rotatePosition_injective _)
    have localEqual := injective equal
    have hz := congrFun localEqual 2
    simp [pos, Matrix.vecHead, Matrix.vecTail] at hz

/-- The exact actual-source interface used by FUP.0 completed-return descent.
The key is already carried by cbpFup; it is not an extra writer assumption. -/
theorem fupZero_stop_return_mem (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (lastPhase : phase.val = root.content.n) :
    (root.fupFrame 0).place (pos (-1) 8 4) ∈
      (Dispatch.SourcePiece.cbpReturn root phase exit key).moves.map
        (fun m => (root.phaseFrame phase.val).place m.1) := by
  exact (fupZero_stop_return_sites root phase exit lastPhase).1

end

end Tile.Construction.Passes.Fup.ZeroStopGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ZeroStopCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Actual FUP pass zero retains the final CBP phase, completed exit, key,
and seam output. Later-pass and same-pass joins cannot enter this shape. -/
theorem fupZero_first_join_return {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.fupStation root 0 column)) :
    ∃ (phase : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
        (root.phaseParity phase.val) (root.phaseStart phase.val))
      (key : exit.key = root.phaseKey phase.val),
      source = .cbpReturn root phase exit key ∧
      phase.val = root.content.n ∧ exit.output = (root.fupWord 0).bits := by
  cases join with
  | cbpFup root phase last exit key output c first =>
    exact ⟨phase, exit, key, rfl, last, output⟩
  | fupNext root pass c d step => omega
  | fupPass root previous current step c first => omega

theorem fupZero_entry_completed_return {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    ∃ (phase : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
        (root.phaseParity phase.val) (root.phaseStart phase.val))
      (key : exit.key = root.phaseKey phase.val),
      before.source = .cbpReturn root phase exit key ∧
      before.index.val + 1 = before.source.moves.length ∧
      phase.val = root.content.n ∧ exit.output = (root.fupWord 0).bits := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    obtain ⟨phase, exit, key, hsource, hphase, houtput⟩ :=
      fupZero_first_join_return root column firstColumn join
    exact ⟨phase, exit, key, hsource, last, hphase, houtput⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fupZero_edge_completed_return (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ (before : Dispatch.Occurrence) (phase : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
        (root.phaseParity phase.val) (root.phaseStart phase.val))
      (key : exit.key = root.phaseKey phase.val),
      source = .dispatch before ∧ before.source = .cbpReturn root phase exit key ∧
      before.index.val + 1 = before.source.moves.length ∧
      phase.val = root.content.n ∧ exit.output = (root.fupWord 0).bits := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    rw [piece] at oldPiece
    cases oldPiece
  | dispatch before after successor =>
    obtain ⟨phase, exit, key, hsource, hlast, hphase, houtput⟩ :=
      fupZero_entry_completed_return root column piece firstColumn firstIndex successor
    exact ⟨before, phase, exit, key, rfl, hsource, hlast, hphase, houtput⟩

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The completed final-CBP return is obtained from this entry's actual
EdgeData. It is a literal prior registration, not a presumed source. -/
theorem fupZero_completed_predecessor {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (terminal : history.NonseedOccurrence) (ht : history.rank terminal < history.rank c)
      (final : Dispatch.Occurrence) (phase : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
        (root.phaseParity phase.val) (root.phaseStart phase.val))
      (key : exit.key = root.phaseKey phase.val),
      (prev terminal ht).source = .dispatch final ∧
      final.source = .cbpReturn root phase exit key ∧
      final.index.val + 1 = final.source.moves.length ∧
      phase.val = root.content.n ∧ exit.output = (root.fupWord 0).bits := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨final, phase, exit, key, hreg, hsource, hlast, hphase, houtput⟩ :=
      fupZero_edge_completed_return (.birth (history.rank c))
        (prev parent hp).source after root column piece firstColumn firstIndex edge
    exact ⟨parent, hp, final, phase, exit, key, hreg, hsource, hlast, hphase, houtput⟩

/-- The actual FUP-zero stop writer is in the completed final-CBP return.
Reuse the accepted canonical cp06 writer descent without copying it. -/
theorem fupZero_stop_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
      ⟨.stop, (root.fupFrame 0).place (pos (-1) 8 4)⟩) := by
  obtain ⟨terminal, ht, final, phase, exit, key,
      hregistered, hpiece, hlast, hphase, houtput⟩ :=
    fupZero_completed_predecessor (prevOf T c hc) reg edgeData after registered
      root column piece firstColumn firstIndex
  have listed : (root.fupFrame 0).place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.frame.place m.1) := by
    change (root.fupFrame 0).place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact Tile.Construction.Passes.Fup.ZeroStopGeometry.fupZero_stop_return_mem root phase exit key
        hphase
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover.completed_dispatch_return_writer
      T terminal (hc ▸ ht) final hregistered root phase exit key hpiece hlast
      ((root.fupFrame 0).place (pos (-1) 8 4)) listed
  have ha : history.rank a < history.rank c := lt_of_le_of_lt hle ht
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root (.fup 0) writer.source := by
    rw [hsource]
    exact ⟨rfl, rfl, hphase⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.fup 0))
      ⟨.stop, (root.fupFrame 0).place (pos (-1) 8 4)⟩ :=
    .dispatchPrevious root (.fup 0) _ writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

theorem strip_stop_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (kind : need.kind = .stop) :
    need = ⟨.stop, frame.place (pos (-1) 8 4)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · rfl
    · cases kind

/-- The exact indexed stop branch of the existing FUP-zero needs. -/
theorem fupZero_stop_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup 0))).length)
    (kind : ((needs hcode hseed (.dispatch root (.fup 0))).get i).kind = .stop) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
      ((needs hcode hseed (.dispatch root (.fup 0))).get i)) := by
  have member : (needs hcode hseed (.dispatch root (.fup 0))).get i ∈
      needs hcode hseed (.dispatch root (.fup 0)) := List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root (.fup 0))).get i ∈
      strip (root.fupWord 0) (root.fupFrame 0) := by
    simpa only [needs] using member
  rw [strip_stop_eq _ _ inStrip kind]
  exact fupZero_stop_cover T c hc reg edgeData after registered
    root column piece firstColumn firstIndex

end

end Tile.Construction.Passes.Fup.ZeroStopCover



end

-- source: Tile.Construction.Passes.Cbp.NonzeroCbpReadCover
section

open Tile.Construction.Passes.Cbp.NonzeroCbpReturnGeometry (cbp_output_length cbpPhase_length cbpPhase_place cbpPhase_column_place)

open Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover (nonzero_cbp_completed_predecessor)

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

/-- One coordinate projection in the existing even source shape. -/
theorem even_store_get (side : Fin 4) (read written : Bool) :
    (((Tile.Construction.Family.Select.evenData side).slots read written)[34 -
      (if read then 4 else 0) - (if written then 2 else 0)]?).map Prod.fst =
      some (pos 2 (if written then 17 else 19) 0) := by
  fin_cases side <;> cases read <;> cases written <;> rfl

/-- One coordinate projection in the installed odd source shape, after the
actual Tile.Construction.Passes.Cbp.Elbow.elbowSlots transformation. The desired site is retained
after the earlier elbow triple; its ordinal is two later than the even site's. -/
theorem odd_store_get (side : Fin 4) (read written : Bool) :
    (((Tile.Construction.Family.Select.oddData side).elbow.slots read written)[36 -
      (if read then 4 else 0) - (if written then 2 else 0)]?).map Prod.fst =
      some (pos 2 (if written then 17 else 19) 0) := by
  fin_cases side <;> cases read <;> cases written <;> rfl

/-- Both branches use cbpData itself, rather than a prospective replacement
shape. No parity rewriting occurs beneath a dependent CbpColumn. -/
theorem cbp_store_get (side : Fin 4) (odd read written : Bool) :
    (((cbpData side odd).slots read written)[(if odd then 36 else 34) -
      (if read then 4 else 0) - (if written then 2 else 0)]?).map Prod.fst =
      some (pos 2 (if written then 17 else 19) 0) := by
  cases odd with
  | false => exact even_store_get side read written
  | true => exact odd_store_get side read written

/-- Membership of the single actual store slot, with its original tile kind
and mode retained in the existential witness. -/
theorem cbp_store_mem (side : Fin 4) (odd read written : Bool) :
    ∃ slot ∈ (cbpData side odd).slots read written,
      slot.1 = pos 2 (if written then 17 else 19) 0 := by
  have h := cbp_store_get side odd read written
  cases hslot : ((cbpData side odd).slots read written)[(if odd then 36 else 34) -
      (if read then 4 else 0) - (if written then 2 else 0)]? with
  | none =>
    rw [hslot] at h
    cases h
  | some slot =>
    refine ⟨slot, List.mem_of_getElem? hslot, ?_⟩
    rw [hslot] at h
    exact Option.some.inj h

/-- Place that actual slot at the source's suffix-indexed station origin. -/
theorem cbp_store_site_mem (frame : NativeFrame) (side : Fin 4)
    (odd read written : Bool) (length column : Nat) :
    frame.place (Position.translate (cbpStationOrigin side odd length column)
        (pos 2 (if written then 17 else 19) 0)) ∈
      ((cbpData side odd).slots read written).map
        (fun slot => frame.place
          (Position.translate (cbpStationOrigin side odd length column) slot.1)) := by
  obtain ⟨slot, member, site⟩ := cbp_store_mem side odd read written
  exact List.mem_map.mpr ⟨slot, member, congrArg
    (fun q => frame.place (Position.translate (cbpStationOrigin side odd length column) q))
      site⟩

/-- The previous dispatch station's existing complete moves list contains
the framed store coordinate, for either actual phase parity. -/
theorem cbpStation_store_site_mem (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column) :
    (root.phaseFrame phase.val).place (Position.translate
        (cbpStationOrigin root.side (root.phaseParity phase.val)
          (root.phaseWord phase.val).bits.length column.val)
        (pos 2 (if trace.row.bp then 17 else 19) 0)) ∈
      (Dispatch.SourcePiece.cbpStation root phase column trace).moves.map
        (fun m => (root.phaseFrame phase.val).place m.1) := by
  simpa only [Dispatch.SourcePiece.moves, List.map_map, Function.comp_def] using
    cbp_store_site_mem (root.phaseFrame phase.val) root.side
      (root.phaseParity phase.val) trace.row.b trace.row.bp
      (root.phaseWord phase.val).bits.length column.val

theorem shift_read (written : Bool) :
    Position.translate (pos 0 17 0) (Tile.Construction.Passes.Delay.Driver.readGuard written) =
      pos 2 (if written then 17 else 19) 0 := by
  cases written <;> funext axis <;>
    fin_cases axis <;> simp
                        [Position.translate, pos, Tile.Construction.Passes.Delay.Driver.readGuard]

/-- The inherited CBP output prefix has exactly the current column length. -/
theorem cbpColumn_prefix_length {side : Fin 4} {odd : Bool} {start : Nat}
    {word : List Bool} {column : Fin word.length}
    (trace : CbpColumn side odd start word column) :
    trace.writtenPrefix.length = column.val := by
  rw [trace.path.length, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt column.isLt)]

/-- A completed source column's existing output-prefix relation identifies
the bit in the final output. Chronology must establish the prefix relation. -/
theorem cbpColumn_written_of_prefix {side : Fin 4} {odd : Bool} {start : Nat}
    {word : List Bool} {column : Fin word.length}
    (trace : CbpColumn side odd start word column) (output : List Bool)
    (writtenPrefixProof : trace.writtenPrefix ++ [trace.row.bp] <+: output) :
    output[column.val]? = some trace.row.bp := by
  have plen := cbpColumn_prefix_length trace
  obtain ⟨tail, ht⟩ := writtenPrefixProof
  rw [← ht, List.getElem?_append_left (by simp [plen]),
    List.getElem?_append_right (le_of_eq plen), plen, Nat.sub_self]
  rfl

/-- The seam output gives the current phase's read bit at the completed
previous-phase column. There is no extra output-bit premise. -/
theorem cbpPhase_read_bit (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
      (root.phaseParity previous.val) (root.phaseStart previous.val))
    (output : exit.output = (root.phaseWord current.val).bits)
    (column : Fin (root.phaseWord previous.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity previous.val) (root.phaseStart previous.val)
      (root.phaseWord previous.val).bits column)
    (writtenPrefixProof : trace.writtenPrefix ++ [trace.row.bp] <+: exit.output) :
    (root.phaseWord current.val).bits[column.val]? = some trace.row.bp := by
  rw [← output]
  exact cbpColumn_written_of_prefix trace exit.output writtenPrefixProof

/-- The current phase's read guard is exactly the previous station's store
site, retaining the native source origin and arbitrary written bit. -/
theorem cbpPhase_read_position (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
      (root.phaseParity previous.val) (root.phaseStart previous.val))
    (step : current.val = previous.val + 1)
    (output : exit.output = (root.phaseWord current.val).bits)
    (column : Nat) (written : Bool) :
    (root.phaseFrame previous.val).place (Position.translate
        (cbpStationOrigin root.side (root.phaseParity previous.val)
          (root.phaseWord previous.val).bits.length column)
        (pos 2 (if written then 17 else 19) 0)) =
      (root.phaseFrame current.val).place (Position.translate
        (columnOrigin (root.phaseWord current.val).bits.length column)
        (Tile.Construction.Passes.Delay.Driver.readGuard written)) := by
  rw [cbpStationOrigin_eq, cbpPhase_length root previous current exit output,
    cbpPhase_column_place root previous current step, shift_read]

/-- Exact read-site membership in the actual preceding CBP station's moves.
This geometry lemma makes no earlier-occurrence or registration assumption. -/
theorem cbpPhase_read_site_mem (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
      (root.phaseParity previous.val) (root.phaseStart previous.val))
    (step : current.val = previous.val + 1)
    (output : exit.output = (root.phaseWord current.val).bits)
    (column : Fin (root.phaseWord previous.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity previous.val) (root.phaseStart previous.val)
      (root.phaseWord previous.val).bits column) :
    (root.phaseFrame current.val).place (Position.translate
        (columnOrigin (root.phaseWord current.val).bits.length column.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard trace.row.bp)) ∈
      (Dispatch.SourcePiece.cbpStation root previous column trace).moves.map
        (fun m => (root.phaseFrame previous.val).place m.1) := by
  have member := cbpStation_store_site_mem root previous column trace
  rw [cbpPhase_read_position root previous current exit step output column.val trace.row.bp]
    at member
  exact member

end

end Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.BlockedOccupied Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Pure join inversion uses an independent source index; the caller can
apply the resulting equality to its literal occurrence.source projection. -/
theorem cbp_reset_join_source {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (join : Dispatch.PieceJoin source (.cbpExtra root phase exit key)) :
    source = .cbpStation root phase exit.column exit.trace := by
  cases join
  rfl

theorem cbp_body_join_source {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (join : Dispatch.PieceJoin source (.cbpReturn root phase exit key)) :
    source = .cbpExtra root phase exit key := by
  cases join
  rfl

/-- Positive-column joins have exactly the cbpNext output-prefix equation. -/
theorem cbp_next_join_source {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (positive : 0 < column.val)
    (join : Dispatch.PieceJoin source (.cbpStation root phase column trace)) :
    ∃ (oldColumn : Fin (root.phaseWord phase.val).bits.length)
      (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits oldColumn),
      source = .cbpStation root phase oldColumn oldTrace ∧
      oldColumn.val + 1 = column.val ∧
      trace.writtenPrefix = oldTrace.writtenPrefix ++ [oldTrace.row.bp] := by
  cases join with
  | cbpNext oldRoot oldPhase oldColumn newColumn oldTrace newTrace step control written =>
    exact ⟨oldColumn, oldTrace, rfl, step.symm, written⟩
  | cbpPhase oldRoot previous current exit key step output c first trace => omega

/-- An extra source is entered from its exact final station or continues
serially. The source's own join carries the completed station index. -/
theorem cbp_extra_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (piece : after.source = .cbpExtra root phase exit key)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .cbpExtra root phase exit key ∨
      (before.source = .cbpStation root phase exit.column exit.trace ∧
        before.index.val + 1 = before.source.moves.length) := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    exact Or.inr ⟨cbp_reset_join_source root phase exit key join, last⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

/-- A return source is entered from the exact extra source or continues
serially. No output trace is reconstructed from an occupancy statement. -/
theorem cbp_return_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (piece : after.source = .cbpReturn root phase exit key)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .cbpReturn root phase exit key ∨
      before.source = .cbpExtra root phase exit key := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    exact Or.inr (cbp_body_join_source root phase exit key join)
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The literal final station of any actual registered CBP extra source.
The full final column trace and completed native list are retained. -/
theorem cbp_extra_last_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
        (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
          (root.phaseParity phase.val) (root.phaseStart phase.val))
        (key : exit.key = root.phaseKey phase.val),
        final.source = .cbpExtra root phase exit key →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (station : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch station ∧
          station.source = .cbpStation root phase exit.column exit.trace ∧
          station.index.val + 1 = station.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root phase exit key hpiece
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases cbp_extra_predecessor root phase exit key hpiece successor with hsame | hstation
        · obtain ⟨a, ha, station, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root phase exit key hsame
          exact ⟨a, ha, station, lt_trans hlt hp, hreg, hsource, hlast⟩
        · exact ⟨parent, hpN, before, hp, hparent, hstation⟩

/-- Any actual CBP return has its literal completed final station strictly
earlier in the same tower, with exactly the return's exit column and trace. -/
theorem cbp_return_last_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
        (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
          (root.phaseParity phase.val) (root.phaseStart phase.val))
        (key : exit.key = root.phaseKey phase.val),
        final.source = .cbpReturn root phase exit key →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (station : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch station ∧
          station.source = .cbpStation root phase exit.column exit.trace ∧
          station.index.val + 1 = station.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root phase exit key hpiece
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases cbp_return_predecessor root phase exit key hpiece successor with hsame | hextra
        · obtain ⟨a, ha, station, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root phase exit key hsame
          exact ⟨a, ha, station, lt_trans hlt hp, hreg, hsource, hlast⟩
        · obtain ⟨a, ha, station, hlt, hreg, hsource, hlast⟩ :=
            cbp_extra_last_station T (history.rank parent) parent hpN rfl before hparent
              root phase exit key hextra
          exact ⟨a, ha, station, lt_trans hlt hp, hreg, hsource, hlast⟩

/-- A predecessor of a positive CBP column stays in its current column
with the same written prefix, or is the completed preceding column whose
written bit was appended by the actual cbpNext seam. -/
theorem cbp_station_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (positive : 0 < column.val)
    (edge : Dispatch.SourceSuccessor before after) :
    ∃ (oldColumn : Fin (root.phaseWord phase.val).bits.length)
      (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits oldColumn),
      before.source = .cbpStation root phase oldColumn oldTrace ∧
      ((oldColumn.val = column.val ∧ oldTrace.writtenPrefix = trace.writtenPrefix) ∨
        (oldColumn.val + 1 = column.val ∧
          before.index.val + 1 = before.source.moves.length ∧
          trace.writtenPrefix = oldTrace.writtenPrefix ++ [oldTrace.row.bp])) := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact ⟨column, trace, source.trans piece, Or.inl ⟨rfl, rfl⟩⟩
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next oldRoot oldPhase oldColumn oldTrace newRoot newPhase newColumn newTrace
        parentSource childSource =>
      have childEq := piece.symm.trans childSource
      cases childEq
      obtain ⟨hroot, hphase, hcolumn, hstate, hwritten, hchoice, htaken⟩ := refinement
      subst oldRoot
      have phaseEq : oldPhase = phase := Fin.ext hphase
      subst oldPhase
      have columnEq : oldColumn = column := Fin.ext hcolumn
      subst oldColumn
      exact ⟨column, oldTrace, parentSource, Or.inl ⟨rfl, hwritten⟩⟩
    · exact refinement.elim
  · rw [piece] at join
    obtain ⟨oldColumn, oldTrace, hsource, hstep, hwritten⟩ :=
      cbp_next_join_source root phase column trace positive join
    exact ⟨oldColumn, oldTrace, hsource, Or.inr ⟨hstep, last, hwritten⟩⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

/-- Every earlier column has a literal completed dispatch-station writer
whose output is a prefix of the current column's written prefix. Pending
row refinements use only their retained writtenPrefix field. -/
theorem cbp_column_ancestor {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
        (column : Fin (root.phaseWord phase.val).bits.length)
        (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
          (root.phaseWord phase.val).bits column),
        final.source = .cbpStation root phase column trace →
        ∀ wanted : Nat, wanted < column.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (station : Dispatch.Occurrence)
          (oldColumn : Fin (root.phaseWord phase.val).bits.length)
          (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
            (root.phaseWord phase.val).bits oldColumn),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch station ∧
          station.source = .cbpStation root phase oldColumn oldTrace ∧
          oldColumn.val = wanted ∧
          station.index.val + 1 = station.source.moves.length ∧
          oldTrace.writtenPrefix ++ [oldTrace.row.bp] <+: trace.writtenPrefix := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root phase column trace hpiece wanted hwanted
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        have sameColumn := congrArg (fun s : Dispatch.SourcePiece => match s with
          | .cbpStation _ _ c _ => c.val
          | _ => 0) (oldPiece.symm.trans hpiece)
        change oldColumn.val = column.val at sameColumn
        omega
      | dispatch before after successor =>
        obtain ⟨oldColumn, oldTrace, hbefore, hold⟩ :=
          cbp_station_predecessor root phase column trace hpiece (by omega) successor
        rcases hold with ⟨hcolumn, hwritten⟩ | ⟨hcolumn, hlast, hwritten⟩
        · obtain ⟨a, ha, station, aColumn, aTrace, hlt, hreg, hsource, hat, halast, hpre⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root phase oldColumn oldTrace hbefore wanted (by omega)
          refine ⟨a, ha, station, aColumn, aTrace, lt_trans hlt hp,
            hreg, hsource, hat, halast, ?_⟩
          rw [← hwritten]
          exact hpre
        · by_cases atOld : wanted = oldColumn.val
          · refine ⟨parent, hpN, before, oldColumn, oldTrace,
              hp, hparent, hbefore, atOld.symm, hlast, ?_⟩
            rw [hwritten]
          · obtain ⟨a, ha, station, aColumn, aTrace, hlt, hreg, hsource, hat, halast, hpre⟩ :=
              ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
                root phase oldColumn oldTrace hbefore wanted (by omega)
            refine ⟨a, ha, station, aColumn, aTrace, lt_trans hlt hp,
              hreg, hsource, hat, halast, ?_⟩
            rw [hwritten]
            exact hpre.trans (List.prefix_append _ _)

/-- Every output column of the actual return has a literal completed
station in the same root/phase, with its written bit in the return output. -/
theorem cbp_completed_column {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (piece : final.source = .cbpReturn root phase exit key)
    (wanted : Nat) (bound : wanted < (root.phaseWord phase.val).bits.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (station : Dispatch.Occurrence)
      (column : Fin (root.phaseWord phase.val).bits.length)
      (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits column),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .dispatch station ∧
      station.source = .cbpStation root phase column trace ∧
      column.val = wanted ∧
      station.index.val + 1 = station.source.moves.length ∧
      trace.writtenPrefix ++ [trace.row.bp] <+: exit.output := by
  obtain ⟨last, hlastN, station, hlastRank, hregistered, hsource, hlast⟩ :=
    cbp_return_last_station T (history.rank terminal) terminal ht rfl final registered
      root phase exit key piece
  by_cases atLast : wanted = exit.column.val
  · refine ⟨last, hlastN, station, exit.column, exit.trace,
      hlastRank, hregistered, hsource, atLast.symm, hlast, ?_⟩
    change exit.output <+: exit.output
    exact ⟨[], by simp⟩
  · have earlier : wanted < exit.column.val := by have := exit.final; omega
    obtain ⟨a, ha, oldStation, column, trace, hlt, hreg, hpiece, hat, hdone, hpre⟩ :=
      cbp_column_ancestor T (history.rank last) last hlastN rfl station hregistered
        root phase exit.column exit.trace hsource wanted earlier
    refine ⟨a, ha, oldStation, column, trace, lt_trans hlt hlastRank,
      hreg, hpiece, hat, hdone, ?_⟩
    change trace.writtenPrefix ++ [trace.row.bp] <+:
      exit.trace.writtenPrefix ++ [exit.trace.row.bp]
    exact hpre.trans (List.prefix_append _ _)

end

end Tile.Construction.Passes.Cbp.NonzeroCbpReadCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.BlockedOccupied Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- A station prior descends only inside the same root and phase. Serial
steps retain the whole source; pending steps retain their own context.
Joins/branches start with empty prior and cannot witness this case. -/
theorem cbp_station_prior_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (q : Position 3)
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
      (hseed := hseed) after).prior)
    (edge : Dispatch.SourceSuccessor before after) :
    ∃ (oldColumn : Fin (root.phaseWord phase.val).bits.length)
      (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits oldColumn),
      before.source = .cbpStation root phase oldColumn oldTrace := by
  change q ∈ (after.source.moves.take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact ⟨column, trace, source.trans piece⟩
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next oldRoot oldPhase oldColumn oldTrace newRoot newPhase newColumn newTrace
        parentSource childSource =>
      have childEq := piece.symm.trans childSource
      cases childEq
      obtain ⟨hroot, hphase, hcolumn, hstate, hwritten, hchoice, htaken⟩ := refinement
      subst oldRoot
      have phaseEq : oldPhase = phase := Fin.ext hphase
      subst oldPhase
      exact ⟨oldColumn, oldTrace, parentSource⟩
    · exact refinement.elim
  · rw [first] at hq
    exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every held station-prefix cell has a literal earlier station writer
in the same dispatch root/phase. The actual physical-prefix condition of a
pending refinement is used by pinned dispatch_prior_step. -/
theorem cbp_station_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
        (column : Fin (root.phaseWord phase.val).bits.length)
        (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
          (root.phaseWord phase.val).bits column),
        final.source = .cbpStation root phase column trace →
        ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
            (hseed := hseed) final).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (writer : Dispatch.Occurrence)
            (oldColumn : Fin (root.phaseWord phase.val).bits.length)
            (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
              (root.phaseWord phase.val).bits oldColumn),
            history.rank a < history.rank terminal ∧
            (T.1 a ha).source = .dispatch writer ∧
            writer.source = .cbpStation root phase oldColumn oldTrace ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root phase column trace hpiece q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        change q ∈ (final.source.moves.take final.index.val).map
          (fun m => final.frame.place m.1) at hq
        rw [first] at hq
        exact (take_zero_map hq).elim
      | dispatch before after successor =>
        obtain ⟨oldColumn, oldTrace, hbefore⟩ :=
          cbp_station_prior_source root phase column trace hpiece q hq successor
        rcases dispatch_prior_step successor hq with hprior | hsite
        · obtain ⟨a, ha, writer, aColumn, aTrace, hlt, hreg, hsource, hposition⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root phase oldColumn oldTrace hbefore q hprior
          exact ⟨a, ha, writer, aColumn, aTrace, lt_trans hlt hp, hreg, hsource, hposition⟩
        · exact ⟨parent, hpN, before, oldColumn, oldTrace, hp, hparent, hbefore, hsite.symm⟩

/-- Every position on a completed actual station list has a literal
writer no later than that station, in its same root and phase. -/
theorem completed_cbp_station_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (piece : final.source = .cbpStation root phase column trace)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence)
      (oldColumn : Fin (root.phaseWord phase.val).bits.length)
      (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits oldColumn),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = .cbpStation root phase oldColumn oldTrace ∧ writer.position = q := by
  have hprefix : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt hprefix with hprior | hcurrent
  · obtain ⟨a, ha, writer, oldColumn, oldTrace, hlt, hreg, hsource, hsite⟩ :=
      cbp_station_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root phase column trace piece q hprior
    exact ⟨a, ha, writer, oldColumn, oldTrace, hlt.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, column, trace, le_rfl, registered, piece, hcurrent.symm⟩

end

end Tile.Construction.Passes.Cbp.NonzeroCbpReadCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every read of the actual nonzero CBP entry is covered by a literal
earlier station writer from the immediately preceding actual dispatch phase.
Completion, output bit, native slot, geometry and chronology are all derived. -/
theorem nonzero_cbp_read_covers {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (entryColumn : Fin (root.phaseWord current.val).bits.length)
    (entryTrace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits entryColumn)
    (piece : after.source = .cbpStation root current entryColumn entryTrace)
    (nonzero : current.val ≠ 0)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0) :
    ∀ column : Fin (root.phaseWord current.val).bits.length,
      Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp current))
        ⟨.read column.val ((root.phaseWord current.val).bits.get column),
          (root.phaseFrame current.val).place
            (Position.translate (columnOrigin (root.phaseWord current.val).bits.length column.val)
              (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord
                  current.val).bits.get column)))⟩) := by
  obtain ⟨terminal, ht, final, previous, exit, key,
      hregistered, hpiece, hlast, hstep, houtput⟩ :=
    nonzero_cbp_completed_predecessor (prevOf T c hc) reg edgeData after registered
      root current entryColumn entryTrace piece nonzero firstColumn firstIndex
  have lengthEq := Tile.Construction.Passes.Cbp.NonzeroCbpReturnGeometry.cbpPhase_length root
      previous current exit houtput
  intro column
  have bound : column.val < (root.phaseWord previous.val).bits.length := by
    rw [← lengthEq]
    exact column.isLt
  obtain ⟨completed, hpN, station, oldColumn, trace, beforeTerminal, stationSource,
      stationPiece, sameColumn, lastSlot, outputPrefix⟩ :=
    cbp_completed_column T terminal (hc ▸ ht) final hregistered
      root previous exit key hpiece column.val bound
  have bitLookup := Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbpPhase_read_bit
    root previous current exit houtput oldColumn trace outputPrefix
  rw [sameColumn, List.getElem?_eq_getElem column.isLt] at bitLookup
  have bit : (root.phaseWord current.val).bits.get column = trace.row.bp :=
    Option.some.inj bitLookup
  let need : Need :=
    ⟨.read column.val ((root.phaseWord current.val).bits.get column),
      (root.phaseFrame current.val).place
        (Position.translate (columnOrigin (root.phaseWord current.val).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord current.val).bits.get
              column)))⟩
  have site : (root.phaseFrame current.val).place
      (Position.translate (columnOrigin (root.phaseWord current.val).bits.length oldColumn.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard trace.row.bp)) = need.position := by
    change (root.phaseFrame current.val).place
        (Position.translate (columnOrigin (root.phaseWord current.val).bits.length oldColumn.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard trace.row.bp)) =
      (root.phaseFrame current.val).place
        (Position.translate (columnOrigin (root.phaseWord current.val).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord current.val).bits.get
              column)))
    rw [sameColumn, bit]
  have atStore := Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbpPhase_read_site_mem
    root previous current exit hstep houtput oldColumn trace
  have listed : need.position ∈ station.source.moves.map
      (fun m => station.frame.place m.1) := by
    change need.position ∈ station.source.moves.map
      (fun m => station.source.frame.place m.1)
    rw [stationPiece]
    exact site ▸ atStore
  obtain ⟨a, haN, writer, writerColumn, writerTrace, noLater,
      writerSource, writerPiece, writerSite⟩ :=
    completed_cbp_station_writer T completed hpN station stationSource
      root previous oldColumn trace stationPiece lastSlot need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt noLater (lt_trans beforeTerminal ht)
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact writerSource
  have precedes : DispatchPrecedes root (.cbp current) writer.source := by
    rw [writerPiece]
    exact ⟨rfl, hstep.symm⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.cbp current)) need :=
    .dispatchPrevious root (.cbp current) need writer precedes writerSite
  change Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp current)) need)
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- The read-tagged members of the unchanged source needs list. -/
theorem nonzero_cbp_read_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (entryColumn : Fin (root.phaseWord current.val).bits.length)
    (entryTrace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits entryColumn)
    (piece : after.source = .cbpStation root current entryColumn entryTrace)
    (nonzero : current.val ≠ 0)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root (.cbp current)))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp current)) need) := by
  have covers := nonzero_cbp_read_covers T c hc reg edgeData after registered
    root current entryColumn entryTrace piece nonzero firstColumn firstIndex
  simp only [needs, strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact covers column
    · exact kind.elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact kind.elim

/-- Every exact needs.get index tagged read is covered at the actual
nonzero CBP entry, in the target form required by EntryRecipeCover. -/
theorem nonzero_cbp_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (entryColumn : Fin (root.phaseWord current.val).bits.length)
    (entryTrace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits entryColumn)
    (piece : after.source = .cbpStation root current entryColumn entryTrace)
    (nonzero : current.val ≠ 0)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp current))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.cbp current))).get i).kind with
      | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp current))
      ((needs hcode hseed (.dispatch root (.cbp current))).get i)) := by
  exact nonzero_cbp_read_mem_cover T c hc reg edgeData after registered
    root current entryColumn entryTrace piece nonzero firstColumn firstIndex _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

end

end Tile.Construction.Passes.Cbp.NonzeroCbpReadCover



end

-- source: Tile.Construction.Select.PhaseZeroReturnCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Select.PhaseZeroReturnCover

namespace Tile.Construction.Select.ReturnGuardGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.BtermLiftJ

noncomputable section

theorem first_cap_get :
    (lowerPiece .first)[25]? =
      some (((0, 18, 1) : Pt), RT.role (.lower .first 25)) := by
  rfl

theorem middle_exit_get :
    (lowerPiece .middle)[27]? =
      some (((0, 19, 0) : Pt), RT.role (.lower .middle 27)) := by
  rfl

theorem lower_mem_seg {ph : Tile.Construction.Family.SelectKeyedRoute.Phase}
    {a : Pt × RT} (ha : a ∈ lowerPiece ph) : a ∈ segPiece ph := by
  simp only [segPiece, List.mem_append]
  tauto

/-- A specified middle segment occurs in the actual descending segment list. -/
theorem middle_move_mem_segs : ∀ (m k : Nat), 1 ≤ k → k ≤ m →
    ∀ a ∈ segPiece .middle, toMove (sh k) a ∈ segsM m
  | 0, k, hk, hkm, a, ha => by omega
  | m + 1, k, hk, hkm, a, ha => by
      by_cases he : k = m + 1
      · subst k
        exact List.mem_append_left _ (List.mem_map_of_mem ha)
      · exact List.mem_append_right _
          (middle_move_mem_segs m k hk (by omega) a ha)

theorem body_cap_move_mem (m : Nat) :
    toMove (sh (m + 1)) (((0, 18, 1) : Pt), RT.role (.lower .first 25)) ∈ bodyM m := by
  have h := lower_mem_seg (List.mem_of_getElem? first_cap_get)
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))

theorem body_exit_move_mem (m k : Nat) (hk : 1 ≤ k) (hkm : k ≤ m) :
    toMove (sh k) (((0, 19, 0) : Pt), RT.role (.lower .middle 27)) ∈ bodyM m := by
  have h := middle_move_mem_segs m k hk hkm _
    (lower_mem_seg (List.mem_of_getElem? middle_exit_get))
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))

/-- Literal source-origin arithmetic, with the valid-column bound retained. -/
theorem columnOrigin_eq (length column : Nat) (hcol : column < length) :
    columnOrigin length column = pos (32 * (column : Int)) 0 0 := by
  have hsub : (length - 1 - column : Nat) + column = length - 1 :=
    Nat.sub_add_cancel (by omega)
  have hi : ((length - 1 - column : Nat) : Int) + (column : Int) =
      ((length - 1 : Nat) : Int) := by exact_mod_cast hsub
  funext axis
  fin_cases axis <;>
    simp [columnOrigin, stationOrigin, Position.translate,
      Tile.Construction.Passes.Driver.Driver.origin_apply,
          Tile.Construction.Passes.Delay.Driver.driver, pos] <;> omega

/-- The final exit and cap coincide at this actual return-body cell. -/
theorem body_cap_mem (length : Nat) (hlen : 0 < length) :
    Position.translate (columnOrigin length (length - 1)) (pos 31 18 1) ∈
      (bodyM (length - 1)).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst) (body_cap_move_mem (length - 1))
  have hp :
      (toMove (sh (length - 1 + 1))
        (((0, 18, 1) : Pt), RT.role (.lower .first 25))).1 =
        Position.translate (columnOrigin length (length - 1)) (pos 31 18 1) := by
    rw [columnOrigin_eq length (length - 1) (by omega)]
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, Position.translate, pos] <;> ring
  rw [hp] at hm
  exact hm

/-- Every nonfinal exit is written by its actual middle-return lower path. -/
theorem body_nonfinal_exit_mem (length column : Nat) (hcol : column + 1 < length) :
    Position.translate (columnOrigin length column) (pos 31 19 0) ∈
      (bodyM (length - 1)).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst)
    (body_exit_move_mem (length - 1) (column + 1) (by omega) (by omega))
  have hp :
      (toMove (sh (column + 1))
        (((0, 19, 0) : Pt), RT.role (.lower .middle 27))).1 =
        Position.translate (columnOrigin length column) (pos 31 19 0) := by
    rw [columnOrigin_eq length column (by omega)]
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, Position.translate, pos] <;> ring
  rw [hp] at hm
  exact hm

/-- Reusing the actual return list changes tile spelling only, not its positions. -/
theorem returnMoves_cells {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) :
    exit.returnMoves.map Prod.fst = (bodyM (word.bits.length - 1)).map Prod.fst := by
  simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem shift_exit_final :
    Position.translate (pos 0 17 0) (Tile.Construction.Passes.Delay.Driver.exitGuard true) =
      pos 31 18 1 := by
  funext axis
  fin_cases axis <;> norm_num [Position.translate, pos,
      Tile.Construction.Passes.Delay.Driver.exitGuard]

theorem shift_exit_nonfinal :
    Position.translate (pos 0 17 0) (Tile.Construction.Passes.Delay.Driver.exitGuard false) =
      pos 31 19 0 := by
  funext axis
  fin_cases axis <;> norm_num [Position.translate, pos,
      Tile.Construction.Passes.Delay.Driver.exitGuard]

theorem shift_cap :
    Position.translate (pos 0 17 0) (pos 31 1 1) = pos 31 18 1 := by
  funext axis
  fin_cases axis <;> norm_num [Position.translate, pos,
      Tile.Construction.Passes.Delay.Driver.exitGuard]

end

end Tile.Construction.Select.ReturnGuardGeometry

namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Select.PhaseZeroReturnCover



end

-- source: Tile.Construction.Passes.Fup.FanExitCapCover
section

set_option autoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanExitCapGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

theorem reverseColumn_reverse {length : Nat} (column : Fin length) :
    length - 1 - (reverseColumn column).val = column.val := by
  change length - 1 - (length - 1 - column.val) = column.val
  have bound := column.isLt
  omega

/-- Source segment zero is exactly the current column's final-guard branch. -/
theorem reverseColumn_final {length : Nat} (column : Fin length) :
    decide ((reverseColumn column).val = 0) =
      decide (column.val + 1 = length) := by
  have bound := column.isLt
  by_cases last : column.val + 1 = length
  · have zero : (reverseColumn column).val = 0 := by
      change length - 1 - column.val = 0
      omega
    simp [zero, last]
  · have nonzero : (reverseColumn column).val ≠ 0 := by
      change length - 1 - column.val ≠ 0
      omega
    simp [nonzero, last]

theorem fan_length_pos (root : Dispatch.Root) :
    0 < root.fanWord.bits.length := by
  simp [Dispatch.Root.fanWord, Dispatch.Root.rawPhaseWord]

/-- Positive-pitch return origin and rebased station origin agree at column c.
The valid-column bound discharges both truncated natural subtractions. -/
theorem route_origin_eq_columnOrigin (pass : Fin 9) (parity : Bool)
    (length column : Nat) (bound : column < length) :
    (Tile.Construction.Passes.Fup.Route.routeDriver pass parity).origin column =
      columnOrigin length column := by
  have hsub : (length - 1 - column : Nat) + column = length - 1 :=
    Nat.sub_add_cancel (by omega)
  have hi : ((length - 1 - column : Nat) : Int) + (column : Int) =
      ((length - 1 : Nat) : Int) := by exact_mod_cast hsub
  funext axis
  fin_cases axis <;>
    simp [columnOrigin, stationOrigin, Position.translate,
      Tile.Construction.Passes.Driver.Driver.origin_apply,
          Tile.Construction.Passes.Fup.Route.routeDriver,
      Tile.Construction.Passes.Delay.Driver.driver, Tile.Construction.Passes.Fup.PieceGenerated.pos,
          pos, Matrix.vecHead, Matrix.vecTail] <;> omega

/-- The existing seam theorem's integer triple is the literal next strip guard. -/
theorem exitGuard_shift (final : Bool) :
    Tile.Construction.Passes.Fup.PieceGenerated.cellPos
        (Tile.Construction.Passes.Fup.SeamTables.shiftV (0, 17, 7)
          (Tile.Construction.Passes.Fup.Fup.exitGuardCell final)) =
      Position.translate (pos 0 17 7) (Tile.Construction.Passes.Delay.Driver.exitGuard final) := by
  cases final <;> funext axis <;> fin_cases axis <;>
    simp [Tile.Construction.Passes.Fup.PieceGenerated.cellPos,
        Tile.Construction.Passes.Fup.PieceGenerated.pos,
      Tile.Construction.Passes.Fup.SeamTables.shiftV,
      Tile.Construction.Passes.Fup.Fup.exitGuardCell,
          Tile.Construction.Passes.Delay.Driver.exitGuard,
      Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

theorem translate_comm (a b p : Position 3) :
    Position.translate a (Position.translate b p) =
      Position.translate b (Position.translate a p) := by
  simp only [Position.translate]
  abel

/-- Literal membership in the actual decoded and label-rendered source segment.
The table's Bool is the source's exact decide(segment.val = 0). -/
theorem fupSegment_shifted_exit_local_mem (root : Dispatch.Root) (previous : Fin 9)
    (segment : Fin (root.fupWord previous).bits.length) :
    Position.translate
        ((Tile.Construction.Passes.Fup.Route.routeDriver previous (root.fupParity previous)).origin
          ((root.fupWord previous).bits.length - 1 - segment.val))
        (Position.translate (pos 0 17 7)
          (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (segment.val = 0)))) ∈
      (Dispatch.SourcePiece.fupSegment root previous segment).moves.map Prod.fst := by
  obtain ⟨entry, member, cell⟩ :=
    Tile.Construction.Passes.Fup.SeamTables.exitGuard_placed previous (root.fupParity previous)
      (decide (segment.val = 0))
  change _ ∈ (Dispatch.fupMoves root.side
      ((Tile.Construction.Passes.Fup.Route.routeDriver previous (root.fupParity previous)).origin
        ((root.fupWord previous).bits.length - 1 - segment.val))
      (Tile.Construction.Passes.Fup.RouteTables.segTable previous (root.fupParity previous)
        (decide (segment.val = 0)))).map Prod.fst
  refine List.mem_map.mpr ⟨
    (Position.translate
      ((Tile.Construction.Passes.Fup.Route.routeDriver previous (root.fupParity previous)).origin
        ((root.fupWord previous).bits.length - 1 - segment.val))
      (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).1,
      Dispatch.fupTile root.side (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).2),
    List.mem_map.mpr ⟨entry, member, rfl⟩, ?_⟩
  change Position.translate _ (Tile.Construction.Passes.Fup.PieceGenerated.cellPos entry.cell) = _
  rw [cell, exitGuard_shift]

/-- Reindex the previous pass's actual segment at the current forward column.
All FUP input lengths, and FAN's input length, are definitionally equal. -/
theorem fupSegment_exit_local_mem (root : Dispatch.Root) (previous : Fin 9)
    (column : Fin (root.fupWord previous).bits.length) :
    Position.translate (pos 0 17 7)
        (Position.translate (columnOrigin (root.fupWord previous).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val + 1 = (root.fupWord previous).bits.length)))) ∈
      (Dispatch.SourcePiece.fupSegment root previous (reverseColumn column)).moves.map
        Prod.fst := by
  have member := fupSegment_shifted_exit_local_mem root previous (reverseColumn column)
  rw [reverseColumn_reverse, reverseColumn_final,
    route_origin_eq_columnOrigin previous (root.fupParity previous)
      (root.fupWord previous).bits.length column.val column.isLt] at member
  rw [translate_comm]
  exact member

/-- Exact current-strip exit membership in the actual preceding FUP segment. -/
theorem fup_exit_segment_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1)
    (column : Fin (root.fupWord current).bits.length) :
    (root.fupFrame current).place
        (Position.translate (columnOrigin (root.fupWord current).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val + 1 = (root.fupWord current).bits.length)))) ∈
      (Dispatch.SourcePiece.fupSegment root previous (reverseColumn column)).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  rw [Tile.Construction.Passes.Fup.HeadStopGeometry.fup_place_from_previous root previous current
      step]
  have member := fupSegment_exit_local_mem root previous column
  have placed := List.mem_map_of_mem (f := (root.fupFrame previous).place) member
  set_option backward.isDefEq.respectTransparency false in
  simpa only [List.map_map, Function.comp_def,
    Dispatch.Root.fupWord, Dispatch.Root.fanWord] using placed

/-- Exact FAN-strip exit membership in the actual FUP-eight segment. -/
theorem fan_exit_segment_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8)
    (column : Fin root.fanWord.bits.length) :
    root.fanFrame.place
        (Position.translate (columnOrigin root.fanWord.bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val + 1 = root.fanWord.bits.length)))) ∈
      (Dispatch.SourcePiece.fupSegment root previous (reverseColumn column)).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  rw [Tile.Construction.Passes.Fup.HeadStopGeometry.fan_place_from_previous root previous last]
  have member := fupSegment_exit_local_mem root previous column
  have placed := List.mem_map_of_mem (f := (root.fupFrame previous).place) member
  set_option backward.isDefEq.respectTransparency false in
  simpa only [List.map_map, Function.comp_def,
    Dispatch.Root.fupWord, Dispatch.Root.fanWord] using placed

/-- The current FUP cap is the final exit guard, written by actual segment zero. -/
theorem fup_cap_segment_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1) :
    (root.fupFrame current).place
        (Position.translate
          (columnOrigin (root.fupWord current).bits.length
            ((root.fupWord current).bits.length - 1)) (pos 31 1 1)) ∈
      (Dispatch.SourcePiece.fupSegment root previous (zeroSegment root previous)).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  have positive := fup_length_pos root current
  let column : Fin (root.fupWord current).bits.length :=
    ⟨(root.fupWord current).bits.length - 1, by omega⟩
  have member := fup_exit_segment_mem root previous current step column
  have segment : reverseColumn column = zeroSegment root previous := by
    apply Fin.ext
    change (root.fupWord current).bits.length - 1 -
      ((root.fupWord current).bits.length - 1) = 0
    exact Nat.sub_self _
  have final : decide (column.val + 1 = (root.fupWord current).bits.length) = true := by
    have last : column.val + 1 = (root.fupWord current).bits.length := by
      dsimp [column]
      omega
    simp [last]
  set_option backward.isDefEq.respectTransparency false in
  simp only [segment, final] at member
  exact member

/-- The FAN cap is the final exit guard, written by actual FUP-eight segment zero. -/
theorem fan_cap_segment_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8) :
    root.fanFrame.place
        (Position.translate
          (columnOrigin root.fanWord.bits.length (root.fanWord.bits.length - 1))
          (pos 31 1 1)) ∈
      (Dispatch.SourcePiece.fupSegment root previous (zeroSegment root previous)).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  have positive := fan_length_pos root
  let column : Fin root.fanWord.bits.length :=
    ⟨root.fanWord.bits.length - 1, by omega⟩
  have member := fan_exit_segment_mem root previous last column
  have segment : reverseColumn column = zeroSegment root previous := by
    apply Fin.ext
    change root.fanWord.bits.length - 1 - (root.fanWord.bits.length - 1) = 0
    exact Nat.sub_self _
  have final : decide (column.val + 1 = root.fanWord.bits.length) = true := by
    have lastColumn : column.val + 1 = root.fanWord.bits.length := by
      dsimp [column]
      omega
    simp [lastColumn]
  set_option backward.isDefEq.respectTransparency false in
  simp only [segment, final] at member
  exact member

/-- Every exit/cap member of the unchanged FUP strip has an exact actual
segment witness. The Kind test only selects source-list constructors. -/
theorem fup_exit_cap_segment_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1)
    (need : Need)
    (member : need ∈ strip (root.fupWord current) (root.fupFrame current))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    ∃ segment : Fin (root.fupWord previous).bits.length,
      need.position ∈
        (Dispatch.SourcePiece.fupSegment root previous segment).moves.map
          (fun move => (root.fupFrame previous).place move.1) := by
  simp only [strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact kind.elim
    · exact ⟨reverseColumn column, fup_exit_segment_mem root previous current step column⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨zeroSegment root previous, fup_cap_segment_mem root previous current step⟩
    · exact kind.elim
    · exact kind.elim

/-- Every exit/cap member of the unchanged FAN strip has an exact segment
witness in FUP-eight. No FAN run or new producer premise is supplied. -/
theorem fan_exit_cap_segment_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8)
    (need : Need) (member : need ∈ strip root.fanWord root.fanFrame)
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    ∃ segment : Fin (root.fupWord previous).bits.length,
      need.position ∈
        (Dispatch.SourcePiece.fupSegment root previous segment).moves.map
          (fun move => (root.fupFrame previous).place move.1) := by
  simp only [strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact kind.elim
    · exact ⟨reverseColumn column, fan_exit_segment_mem root previous last column⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨zeroSegment root previous, fan_cap_segment_mem root previous last⟩
    · exact kind.elim
    · exact kind.elim

end

end Tile.Construction.Passes.Fup.FanExitCapGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem fupHead_join_segment {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (join : Dispatch.PieceJoin source (.fupHead root pass)) :
    ∃ segment : Fin (root.fupWord pass).bits.length,
      source = .fupSegment root pass segment ∧
      segment.val + 1 = (root.fupWord pass).bits.length := by
  cases join with
  | fupHead root pass segment last => exact ⟨segment, rfl, last⟩

theorem fupSegment_join_previous {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length) (positive : 0 < segment.val)
    (join : Dispatch.PieceJoin source (.fupSegment root pass segment)) :
    ∃ previous : Fin (root.fupWord pass).bits.length,
      source = .fupSegment root pass previous ∧ segment.val = previous.val + 1 := by
  cases join with
  | fupFirstSegment root pass segment first => omega
  | fupSegment root pass previous current step => exact ⟨previous, rfl, step⟩

theorem fupHead_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (piece : after.source = .fupHead root pass)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fupHead root pass ∨
      ∃ segment : Fin (root.fupWord pass).bits.length,
        before.source = .fupSegment root pass segment ∧
        before.index.val + 1 = before.source.moves.length ∧
        segment.val + 1 = (root.fupWord pass).bits.length := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    obtain ⟨segment, hsource, hlast⟩ := fupHead_join_segment root pass join
    exact Or.inr ⟨segment, hsource, last, hlast⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fupSegment_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length) (positive : 0 < segment.val)
    (piece : after.source = .fupSegment root pass segment)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fupSegment root pass segment ∨
      ∃ previous : Fin (root.fupWord pass).bits.length,
        before.source = .fupSegment root pass previous ∧
        before.index.val + 1 = before.source.moves.length ∧
        segment.val = previous.val + 1 := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    obtain ⟨previous, hsource, hstep⟩ :=
      fupSegment_join_previous root pass segment positive join
    exact Or.inr ⟨previous, hsource, last, hstep⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An actual registered head has an earlier actual completed last segment.
No completion or presence premise for that segment is assumed. -/
theorem fupHead_last_segment {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9), final.source = .fupHead root pass →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence) (segment : Fin (root.fupWord pass).bits.length),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fupSegment root pass segment ∧
          before.index.val + 1 = before.source.moves.length ∧
          segment.val + 1 = (root.fupWord pass).bits.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass hpiece
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fupHead_predecessor root pass hpiece successor with same | previous
        · obtain ⟨a, ha, writer, segment, hlt, hreg, hsource, hlast, hsegment⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass same
          exact ⟨a, ha, writer, segment, lt_trans hlt hp, hreg, hsource, hlast, hsegment⟩
        · obtain ⟨segment, hsource, hlast, hsegment⟩ := previous
          exact ⟨parent, hpN, before, segment, hp, hparent, hsource, hlast, hsegment⟩

/-- Every strictly earlier segment index has an actual completed ancestor.
Serial edges preserve the current segment; segment joins supply completion. -/
theorem fupSegment_earlier_segment {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9)
        (segment target : Fin (root.fupWord pass).bits.length),
        final.source = .fupSegment root pass segment → target.val < segment.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fupSegment root pass target ∧
          before.index.val + 1 = before.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass segment target hpiece htarget
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fupSegment_predecessor root pass segment (by omega) hpiece successor with
          same | previous
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass segment target same htarget
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩
        · obtain ⟨previous, hsource, hlast, hstep⟩ := previous
          by_cases equal : target.val = previous.val
          · have indexEqual : target = previous := Fin.ext equal
            subst target
            exact ⟨parent, hpN, before, hp, hparent, hsource, hlast⟩
          · have targetBefore : target.val < previous.val := by omega
            obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
              ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
                root pass previous target hsource targetBefore
            exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩

/-- Every segment of the actual previous pass is registered and completed
strictly before its registered head. This is the geometry-facing producer. -/
theorem fupHead_completed_segment {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (pass : Fin 9) (piece : final.source = .fupHead root pass)
    (target : Fin (root.fupWord pass).bits.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (before : Dispatch.Occurrence),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .dispatch before ∧
      before.source = .fupSegment root pass target ∧
      before.index.val + 1 = before.source.moves.length := by
  obtain ⟨last, hlastN, lastSource, segment, hlastRank, hlastReg,
      hlastPiece, hlastSlot, hlastColumn⟩ :=
    fupHead_last_segment T (history.rank terminal) terminal ht rfl final registered
      root pass piece
  by_cases equal : target.val = segment.val
  · have indexEqual : target = segment := Fin.ext equal
    subst target
    exact ⟨last, hlastN, lastSource, hlastRank, hlastReg, hlastPiece, hlastSlot⟩
  · have targetBefore : target.val < segment.val := by
      have targetBound := target.isLt
      omega
    obtain ⟨a, ha, before, hlt, hreg, hsource, hslot⟩ :=
      fupSegment_earlier_segment T (history.rank last) last hlastN rfl lastSource hlastReg
        root pass segment target hlastPiece targetBefore
    exact ⟨a, ha, before, lt_trans hlt hlastRank, hreg, hsource, hslot⟩

end

end Tile.Construction.Passes.Fup.FanExitCapCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.BlockedOccupied

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A nonempty prior within a FUP segment can only descend through a serial
edge in that exact same source. Pending refinements only target CBP stations. -/
theorem fupSegment_prior_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupSegment root pass segment)
    (q : Position 3)
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
      (hseed := hseed) after).prior)
    (edge : Dispatch.SourceSuccessor before after) : before.source = after.source := by
  change q ∈ (after.source.moves.take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact source
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [first] at hq
    exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

/-- Literal earlier writer in the exact registered FUP segment, obtained by
strong rank descent through existing Tower EdgeData and dispatch_prior_step. -/
theorem fupSegment_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9)
        (segment : Fin (root.fupWord pass).bits.length),
        final.source = .fupSegment root pass segment →
        ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
            (hseed := hseed) final).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (writer : Dispatch.Occurrence),
            history.rank a < history.rank terminal ∧
            (T.1 a ha).source = .dispatch writer ∧
            writer.source = .fupSegment root pass segment ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass segment hpiece q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        have hsame := fupSegment_prior_source root pass segment hpiece q hq successor
        have hbefore := hsame.trans hpiece
        rcases dispatch_prior_step successor hq with hprior | hsite
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hposition⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass segment hbefore q hprior
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hposition⟩
        · exact ⟨parent, hpN, before, hp, hparent, hbefore, hsite.symm⟩

/-- Every listed cell of the actual completed segment has a registered writer
in that same segment no later than its terminal. No assumed presence is used
by the final entry adapters: their listed-cell proof comes from the source. -/
theorem completed_fupSegment_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length)
    (piece : final.source = .fupSegment root pass segment)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = .fupSegment root pass segment ∧ writer.position = q := by
  have hprefix : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt hprefix with hprior | hcurrent
  · obtain ⟨a, ha, writer, hlt, hreg, hsource, hsite⟩ :=
      fupSegment_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root pass segment piece q hprior
    exact ⟨a, ha, writer, hlt.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, le_rfl, registered, piece, hcurrent.symm⟩

end

end Tile.Construction.Passes.Fup.FanExitCapCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem fup_exit_cap_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (need : Need)
    (member : need ∈ needs hcode hseed (.dispatch root (.fup current)))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current)) need) := by
  obtain ⟨head, hhead, headSource, previous, hheadReg, hheadPiece, hheadLast, hstep⟩ :=
    Tile.Construction.Passes.Fup.FanStopCover.fup_completed_head_predecessor
      (prevOf T c hc) reg edgeData after registered
      root current column piece nonzero firstColumn firstIndex
  have inStrip : need ∈ strip (root.fupWord current) (root.fupFrame current) := by
    simpa only [needs] using member
  obtain ⟨segment, atSegment⟩ :=
    Tile.Construction.Passes.Fup.FanExitCapGeometry.fup_exit_cap_segment_mem
      root previous current hstep need inStrip kind
  obtain ⟨terminal, htN, final, hsegmentRank, hregistered, hpiece, hlast⟩ :=
    fupHead_completed_segment T head (hc ▸ hhead) headSource hheadReg
      root previous hheadPiece segment
  have listed : need.position ∈ final.source.moves.map (fun m => final.frame.place m.1) := by
    change need.position ∈ final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact atSegment
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupSegment_writer T terminal htN final hregistered
      root previous segment hpiece hlast need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt hle (lt_trans hsegmentRank hhead)
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root (.fup current) writer.source := by
    rw [hsource]
    exact ⟨rfl, hstep.symm⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.fup current)) need :=
    .dispatchPrevious root (.fup current) need writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

theorem fan_exit_cap_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root .fan))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan) need) := by
  obtain ⟨head, hhead, headSource, previous, hheadReg, hheadPiece, hheadLast, hpass⟩ :=
    Tile.Construction.Passes.Fup.FanStopCover.fan_completed_head_predecessor
      (prevOf T c hc) reg edgeData after registered root column piece firstColumn firstIndex
  have inStrip : need ∈ strip root.fanWord root.fanFrame := by
    simpa only [needs] using member
  obtain ⟨segment, atSegment⟩ :=
    Tile.Construction.Passes.Fup.FanExitCapGeometry.fan_exit_cap_segment_mem
      root previous hpass need inStrip kind
  obtain ⟨terminal, htN, final, hsegmentRank, hregistered, hpiece, hlast⟩ :=
    fupHead_completed_segment T head (hc ▸ hhead) headSource hheadReg
      root previous hheadPiece segment
  have listed : need.position ∈ final.source.moves.map (fun m => final.frame.place m.1) := by
    change need.position ∈ final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact atSegment
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupSegment_writer T terminal htN final hregistered
      root previous segment hpiece hlast need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt hle (lt_trans hsegmentRank hhead)
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root .fan writer.source := by
    rw [hsource]
    exact ⟨rfl, hpass⟩
  let recipe : Recipe code hcode hseed (.dispatch root .fan) need :=
    .dispatchPrevious root .fan need writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- Every actual indexed later-FUP exit/cap need, unchanged. -/
theorem fup_exit_cap_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup current))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.fup current))).get i).kind with
      | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ((needs hcode hseed (.dispatch root (.fup current))).get i)) := by
  exact fup_exit_cap_mem_cover T c hc reg edgeData after registered
    root current column piece nonzero firstColumn firstIndex _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

/-- Every actual indexed FAN exit/cap need, unchanged. -/
theorem fan_exit_cap_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length)
    (kind : match ((needs hcode hseed (.dispatch root .fan)).get i).kind with
      | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  exact fan_exit_cap_mem_cover T c hc reg edgeData after registered
    root column piece firstColumn firstIndex _ (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

end

end Tile.Construction.Passes.Fup.FanExitCapCover



end

-- source: Tile.Construction.Passes.Fup.FanParentCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanParentCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The actual FUP entry seam distinguishes the last CBP phase at pass
zero from the immediately preceding FUP pass at each later pass. -/
theorem fup_first_join_precedes {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.fupStation root pass column)) :
    DispatchPrecedes root (.fup pass) source := by
  cases join with
  | cbpFup root phase last exit key output c first => exact ⟨rfl, rfl, last⟩
  | fupNext root pass c d step => omega
  | fupPass root previous current step c first => exact ⟨rfl, step.symm⟩

/-- The actual FAN entry seam is the head of FUP pass 8, not an arbitrary
same-root FUP source or a same-pass FAN station. -/
theorem fan_first_join_precedes {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.fanStation root column)) :
    DispatchPrecedes root .fan source := by
  cases join with
  | fupFan root pass last c first => exact ⟨rfl, last⟩
  | fanNext root c d step => omega

theorem fup_entry_precedes {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    DispatchPrecedes root (.fup pass) before.source := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    exact fup_first_join_precedes root pass column firstColumn join
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fan_entry_precedes {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    DispatchPrecedes root .fan before.source := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    exact fan_first_join_precedes root column firstColumn join
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

/-- Existing station-origin-at-zero geometry, applied to FUP's own driver. -/
theorem fup_entry_parent_position (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    after.predecessorPosition = (root.fupFrame pass).place (pos (-1) 1 0) := by
  unfold Dispatch.Occurrence.predecessorPosition Dispatch.Occurrence.predecessorLocal
  rw [dif_pos firstIndex]
  change after.source.frame.place after.source.producer = _
  rw [piece]
  change (root.fupFrame pass).place (Position.translate
      (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
        (root.fupWord pass).bits.length column.val) (pos (-1) 1 0)) = _
  simp [firstColumn, Tile.Construction.Select.SeamReification.stationOrigin_zero,
      Position.translate]

/-- Existing station-origin-at-zero geometry, applied to FAN's own driver. -/
theorem fan_entry_parent_position (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    after.predecessorPosition = root.fanFrame.place (pos (-1) 1 0) := by
  unfold Dispatch.Occurrence.predecessorPosition Dispatch.Occurrence.predecessorLocal
  rw [dif_pos firstIndex]
  change after.source.frame.place after.source.producer = _
  rw [piece]
  change root.fanFrame.place (Position.translate
      (stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity)
        root.fanWord.bits.length column.val) (pos (-1) 1 0)) = _
  simp [firstColumn, Tile.Construction.Select.SeamReification.stationOrigin_zero,
      Position.translate]

/-- FUP cannot have a SELECT-to-CBP entry edge. Its actual dispatch parent
has the exact allowed previous phase and the exact parent need position. -/
theorem fup_edge_parent (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ before : Dispatch.Occurrence, source = .dispatch before ∧
      DispatchPrecedes root (.fup pass) before.source ∧
      before.position = (root.fupFrame pass).place (pos (-1) 1 0) := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    rw [piece] at oldPiece
    cases oldPiece
  | dispatch before after successor =>
    exact ⟨before, rfl,
      fup_entry_precedes root pass column piece firstColumn firstIndex successor,
      successor.position.trans
        (fup_entry_parent_position after root pass column piece firstColumn firstIndex)⟩

theorem fan_edge_parent (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ before : Dispatch.Occurrence, source = .dispatch before ∧
      DispatchPrecedes root .fan before.source ∧
      before.position = root.fanFrame.place (pos (-1) 1 0) := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    rw [piece] at oldPiece
    cases oldPiece
  | dispatch before after successor =>
    exact ⟨before, rfl,
      fan_entry_precedes root column piece firstColumn firstIndex successor,
      successor.position.trans
        (fan_entry_parent_position after root column piece firstColumn firstIndex)⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem fup_registered_parent {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
      (before : Dispatch.Occurrence),
      (prev a ha).source = .dispatch before ∧
      DispatchPrecedes root (.fup pass) before.source ∧
      before.position = (root.fupFrame pass).place (pos (-1) 1 0) := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨before, hsource, hprevious, hsite⟩ := fup_edge_parent
      (.birth (history.rank c)) (prev parent hp).source after root pass column
      piece firstColumn firstIndex edge
    exact ⟨parent, hp, before, hsource, hprevious, hsite⟩

theorem fan_registered_parent {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
      (before : Dispatch.Occurrence),
      (prev a ha).source = .dispatch before ∧
      DispatchPrecedes root .fan before.source ∧
      before.position = root.fanFrame.place (pos (-1) 1 0) := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨before, hsource, hprevious, hsite⟩ := fan_edge_parent
      (.birth (history.rank c)) (prev parent hp).source after root column
      piece firstColumn firstIndex edge
    exact ⟨parent, hp, before, hsource, hprevious, hsite⟩

theorem fup_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover prev (.dispatch root (.fup pass))
      ⟨.parent, (root.fupFrame pass).place (pos (-1) 1 0)⟩) := by
  obtain ⟨parent, hp, before, hsource, hprevious, hsite⟩ :=
    fup_registered_parent prev reg edgeData after registered
      root pass column piece firstColumn firstIndex
  let recipe : Recipe code hcode hseed (.dispatch root (.fup pass))
      ⟨.parent, (root.fupFrame pass).place (pos (-1) 1 0)⟩ :=
    .dispatchPrevious root (.fup pass) _ before hprevious hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch before) = some source at hwriter
    cases hwriter
    exact ⟨parent, hp, hsource⟩
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

theorem fan_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover prev (.dispatch root .fan)
      ⟨.parent, root.fanFrame.place (pos (-1) 1 0)⟩) := by
  obtain ⟨parent, hp, before, hsource, hprevious, hsite⟩ :=
    fan_registered_parent prev reg edgeData after registered
      root column piece firstColumn firstIndex
  let recipe : Recipe code hcode hseed (.dispatch root .fan)
      ⟨.parent, root.fanFrame.place (pos (-1) 1 0)⟩ :=
    .dispatchPrevious root .fan _ before hprevious hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch before) = some source at hwriter
    cases hwriter
    exact ⟨parent, hp, hsource⟩
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- Unchanged generic strip inversion, reused from checkpoint04's private
list helper. This administrative adapter is not claimed as new CBP credit. -/
theorem strip_parent_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (kind : need.kind = .parent) :
    need = ⟨.parent, frame.place (pos (-1) 1 0)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · cases kind
    · rfl

/-- Every exact parent-tagged FUP needs index, for all nine actual passes. -/
theorem fup_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup pass))).length)
    (kind : ((needs hcode hseed (.dispatch root (.fup pass))).get i).kind = .parent) :
    Nonempty (SourceCover prev (.dispatch root (.fup pass))
      ((needs hcode hseed (.dispatch root (.fup pass))).get i)) := by
  have member : (needs hcode hseed (.dispatch root (.fup pass))).get i ∈
      needs hcode hseed (.dispatch root (.fup pass)) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root (.fup pass))).get i ∈
      strip (root.fupWord pass) (root.fupFrame pass) := by
    simpa only [needs] using member
  rw [strip_parent_eq _ _ inStrip kind]
  exact fup_parent_cover prev reg edgeData after registered
    root pass column piece firstColumn firstIndex

/-- The exact parent-tagged FAN needs index at its actual entry. -/
theorem fan_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length)
    (kind : ((needs hcode hseed (.dispatch root .fan)).get i).kind = .parent) :
    Nonempty (SourceCover prev (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  have member : (needs hcode hseed (.dispatch root .fan)).get i ∈
      needs hcode hseed (.dispatch root .fan) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root .fan)).get i ∈
      strip root.fanWord root.fanFrame := by
    simpa only [needs] using member
  rw [strip_parent_eq _ _ inStrip kind]
  exact fan_parent_cover prev reg edgeData after registered
    root column piece firstColumn firstIndex

end

end Tile.Construction.Passes.Fup.FanParentCover



end

-- source: Tile.Construction.Passes.Fup.ZeroReadCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ZeroReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

/-- The existing cbpFup output equality identifies the actual common length. -/
theorem fupZero_length (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (output : exit.output = (root.fupWord 0).bits) :
    (root.fupWord 0).bits.length = (root.phaseWord phase.val).bits.length := by
  exact (congrArg List.length output).symm.trans
    (Tile.Construction.Passes.Cbp.NonzeroCbpReturnGeometry.cbp_output_length exit)

/-- The common column offset commutes with the actual last-CBP/FUP.0 frame shift. -/
theorem fupZero_column_place (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (lastPhase : phase.val = root.content.n)
    (o p : Position 3) :
    (root.fupFrame 0).place (Position.translate o p) =
      (root.phaseFrame phase.val).place
        (Position.translate o (Position.translate (pos 0 17 0) p)) := by
  rw [Tile.Construction.Passes.Fup.ZeroStopGeometry.fupZero_place_from_last_cbp root phase
      lastPhase]
  congr 1
  funext axis
  simp [Position.translate]
  ring

theorem shift_read (written : Bool) :
    Position.translate (pos 0 17 0) (Tile.Construction.Passes.Delay.Driver.readGuard written) =
      pos 2 (if written then 17 else 19) 0 := by
  cases written <;> funext axis <;>
    fin_cases axis <;> simp
                        [Position.translate, pos, Tile.Construction.Passes.Delay.Driver.readGuard,
      Matrix.vecHead, Matrix.vecTail]

/-- The actual completed source prefix determines the requested FUP.0 bit. -/
theorem fupZero_read_bit (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (output : exit.output = (root.fupWord 0).bits)
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (writtenPrefixProof : trace.writtenPrefix ++ [trace.row.bp] <+: exit.output) :
    (root.fupWord 0).bits[column.val]? = some trace.row.bp := by
  rw [← output]
  exact Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbpColumn_written_of_prefix
    trace exit.output writtenPrefixProof

/-- The native source store coordinate is exactly the current FUP.0 read site. -/
theorem fupZero_read_position (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (lastPhase : phase.val = root.content.n)
    (output : exit.output = (root.fupWord 0).bits)
    (column : Nat) (written : Bool) :
    (root.phaseFrame phase.val).place (Position.translate
        (cbpStationOrigin root.side (root.phaseParity phase.val)
          (root.phaseWord phase.val).bits.length column)
        (pos 2 (if written then 17 else 19) 0)) =
      (root.fupFrame 0).place (Position.translate
        (columnOrigin (root.fupWord 0).bits.length column)
        (Tile.Construction.Passes.Delay.Driver.readGuard written)) := by
  rw [cbpStationOrigin_eq, fupZero_length root phase exit output,
    fupZero_column_place root phase lastPhase, shift_read]

/-- Literal membership in the existing completed CBP station moves. -/
theorem fupZero_read_site_mem (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (lastPhase : phase.val = root.content.n)
    (output : exit.output = (root.fupWord 0).bits)
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column) :
    (root.fupFrame 0).place (Position.translate
        (columnOrigin (root.fupWord 0).bits.length column.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard trace.row.bp)) ∈
      (Dispatch.SourcePiece.cbpStation root phase column trace).moves.map
        (fun m => (root.phaseFrame phase.val).place m.1) := by
  have member := Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbpStation_store_site_mem
    root phase column trace
  rw [fupZero_read_position root phase exit lastPhase output column.val trace.row.bp]
    at member
  exact member

end

end Tile.Construction.Passes.Fup.ZeroReadGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ZeroReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every read of the actual FUP.0 entry is covered by a literal
earlier station writer from the immediately preceding actual dispatch phase.
Completion, output bit, native slot, geometry and chronology are all derived. -/
theorem fupZero_read_covers {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (entryColumn : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 entryColumn)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0) :
    ∀ column : Fin (root.fupWord 0).bits.length,
      Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
        ⟨.read column.val ((root.fupWord 0).bits.get column),
          (root.fupFrame 0).place
            (Position.translate (columnOrigin (root.fupWord 0).bits.length column.val)
              (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord 0).bits.get
                  column)))⟩) := by
  obtain ⟨terminal, ht, final, phase, exit, key,
      hregistered, hpiece, hlast, hphase, houtput⟩ :=
    Tile.Construction.Passes.Fup.ZeroStopCover.fupZero_completed_predecessor (prevOf T c hc) reg
        edgeData after registered
      root entryColumn piece firstColumn firstIndex
  have lengthEq := Tile.Construction.Passes.Fup.ZeroReadGeometry.fupZero_length root phase exit
      houtput
  intro column
  have bound : column.val < (root.phaseWord phase.val).bits.length := by
    rw [← lengthEq]
    exact column.isLt
  obtain ⟨completed, hpN, station, oldColumn, trace, beforeTerminal, stationSource,
      stationPiece, sameColumn, lastSlot, outputPrefix⟩ :=
    Tile.Construction.Passes.Cbp.NonzeroCbpReadCover.cbp_completed_column T terminal (hc ▸ ht) final
        hregistered
      root phase exit key hpiece column.val bound
  have bitLookup := Tile.Construction.Passes.Fup.ZeroReadGeometry.fupZero_read_bit
    root phase exit houtput oldColumn trace outputPrefix
  rw [sameColumn, List.getElem?_eq_getElem column.isLt] at bitLookup
  have bit : (root.fupWord 0).bits.get column = trace.row.bp :=
    Option.some.inj bitLookup
  let need : Need :=
    ⟨.read column.val ((root.fupWord 0).bits.get column),
      (root.fupFrame 0).place
        (Position.translate (columnOrigin (root.fupWord 0).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord 0).bits.get column)))⟩
  have site : (root.fupFrame 0).place
      (Position.translate (columnOrigin (root.fupWord 0).bits.length oldColumn.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard trace.row.bp)) = need.position := by
    change (root.fupFrame 0).place
        (Position.translate (columnOrigin (root.fupWord 0).bits.length oldColumn.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard trace.row.bp)) =
      (root.fupFrame 0).place
        (Position.translate (columnOrigin (root.fupWord 0).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord 0).bits.get column)))
    rw [sameColumn, bit]
  have atStore := Tile.Construction.Passes.Fup.ZeroReadGeometry.fupZero_read_site_mem
    root phase exit hphase houtput oldColumn trace
  have listed : need.position ∈ station.source.moves.map
      (fun m => station.frame.place m.1) := by
    change need.position ∈ station.source.moves.map
      (fun m => station.source.frame.place m.1)
    rw [stationPiece]
    exact site ▸ atStore
  obtain ⟨a, haN, writer, writerColumn, writerTrace, noLater,
      writerSource, writerPiece, writerSite⟩ :=
    Tile.Construction.Passes.Cbp.NonzeroCbpReadCover.completed_cbp_station_writer T completed hpN
        station stationSource
      root phase oldColumn trace stationPiece lastSlot need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt noLater (lt_trans beforeTerminal ht)
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact writerSource
  have precedes : DispatchPrecedes root (.fup 0) writer.source := by
    rw [writerPiece]
    exact ⟨rfl, rfl, hphase⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.fup 0)) need :=
    .dispatchPrevious root (.fup 0) need writer precedes writerSite
  change Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0)) need)
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- The read-tagged members of the unchanged source needs list. -/
theorem fupZero_read_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (entryColumn : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 entryColumn)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root (.fup 0)))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0)) need) := by
  have covers := fupZero_read_covers T c hc reg edgeData after registered
    root entryColumn piece firstColumn firstIndex
  simp only [needs, strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact covers column
    · exact kind.elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact kind.elim

/-- Every exact needs.get index tagged read is covered at the actual
FUP.0 entry, in the target form required by EntryRecipeCover. -/
theorem fupZero_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (entryColumn : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 entryColumn)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup 0))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.fup 0))).get i).kind with
      | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
      ((needs hcode hseed (.dispatch root (.fup 0))).get i)) := by
  exact fupZero_read_mem_cover T c hc reg edgeData after registered
    root entryColumn piece firstColumn firstIndex _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

end

end Tile.Construction.Passes.Fup.ZeroReadCover



end

-- source: Tile.Construction.Passes.Fup.ZeroExitCapCover
section

namespace Tile.Construction.Passes.Fup.ZeroExitCapGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

/-- FUP.0's actual frame transports each column offset without altering it. -/
theorem fupZero_column_place (root : Dispatch.Root)
    (phase : Fin (root.content.n+1)) (lastPhase : phase.val = root.content.n)
    (offset point : Position 3) :
    (root.fupFrame 0).place (Position.translate offset point) =
      (root.phaseFrame phase.val).place
        (Position.translate offset (Position.translate (pos 0 17 0) point)) := by
  rw [Tile.Construction.Passes.Fup.ZeroStopGeometry.fupZero_place_from_last_cbp root phase
      lastPhase]
  congr 1
  funext axis
  simp [Position.translate]
  ring

/-- The actual completed return's output equation gives the required common length. -/
theorem fupZero_length (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (output : exit.output = (root.fupWord 0).bits) :
    (root.fupWord 0).bits.length = (root.phaseWord phase.val).bits.length :=
  (congrArg List.length output).symm.trans
    (Tile.Construction.Passes.Cbp.NonzeroCbpReturnGeometry.cbp_output_length exit)

/-- Every current cap/exit position is in the exact completed previous return.
All fields are retained by the existing cbpFup edge, not a writer premise. -/
theorem fupZero_exit_cap_sites (root : Dispatch.Root)
    (phase : Fin (root.content.n+1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (lastPhase : phase.val = root.content.n)
    (output : exit.output = (root.fupWord 0).bits) :
    ((root.fupFrame 0).place
      (Position.translate
        (columnOrigin (root.fupWord 0).bits.length ((root.fupWord 0).bits.length-1))
        (pos 31 1 1)) ∈
      exit.returnMoves.map (fun move => (root.phaseFrame phase.val).place move.1)) ∧
    ∀ column : Fin (root.fupWord 0).bits.length,
      (root.fupFrame 0).place
        (Position.translate (columnOrigin (root.fupWord 0).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val+1 = (root.fupWord 0).bits.length)))) ∈
        exit.returnMoves.map (fun move => (root.phaseFrame phase.val).place move.1) := by
  have lengthEq := fupZero_length root phase exit output
  have positive : 0 < (root.phaseWord phase.val).bits.length :=
    lt_of_le_of_lt (Nat.zero_le _) exit.column.isLt
  have transfer : ∀ q : Position 3,
      q ∈ (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
          ((root.phaseWord phase.val).bits.length-1)).map Prod.fst →
      ∀ site : Position 3, site = (root.phaseFrame phase.val).place q →
      site ∈ exit.returnMoves.map (fun move => (root.phaseFrame phase.val).place move.1) := by
    intro q member site siteEq
    rw [← Tile.Construction.Select.ReturnGuardGeometry.returnMoves_cells exit] at member
    obtain ⟨move, listed, point⟩ := List.mem_map.mp member
    rw [siteEq]
    exact List.mem_map.mpr ⟨move, listed, congrArg (root.phaseFrame phase.val).place point⟩
  constructor
  · apply transfer (Position.translate
      (columnOrigin (root.phaseWord phase.val).bits.length
        ((root.phaseWord phase.val).bits.length-1)) (pos 31 18 1))
    · exact Tile.Construction.Select.ReturnGuardGeometry.body_cap_mem _ positive
    · rw [lengthEq, fupZero_column_place root phase lastPhase,
        Tile.Construction.Select.ReturnGuardGeometry.shift_cap]
  · intro column
    have bound : column.val < (root.phaseWord phase.val).bits.length := by
      rw [← lengthEq]
      exact column.isLt
    by_cases final : column.val+1 = (root.phaseWord phase.val).bits.length
    · have col : column.val = (root.phaseWord phase.val).bits.length-1 := by omega
      apply transfer (Position.translate
        (columnOrigin (root.phaseWord phase.val).bits.length
          ((root.phaseWord phase.val).bits.length-1)) (pos 31 18 1))
      · exact Tile.Construction.Select.ReturnGuardGeometry.body_cap_mem _ positive
      · simp only [lengthEq, final, decide_true]
        rw [fupZero_column_place root phase lastPhase,
          Tile.Construction.Select.ReturnGuardGeometry.shift_exit_final, col]
    · apply transfer (Position.translate
        (columnOrigin (root.phaseWord phase.val).bits.length column.val) (pos 31 19 0))
      · exact Tile.Construction.Select.ReturnGuardGeometry.body_nonfinal_exit_mem _ _ (by omega)
      · simp only [lengthEq, final, decide_false]
        rw [fupZero_column_place root phase lastPhase,
          Tile.Construction.Select.ReturnGuardGeometry.shift_exit_nonfinal]

/-- The unchanged FUP.0 strip's exit/cap need is written by this exact
actual-source return list; no equal-position source is substituted. -/
theorem fupZero_exit_cap_return_mem (root : Dispatch.Root)
    (phase : Fin (root.content.n+1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (lastPhase : phase.val = root.content.n)
    (output : exit.output = (root.fupWord 0).bits)
    (need : Need) (member : need ∈ strip (root.fupWord 0) (root.fupFrame 0))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    need.position ∈ (Dispatch.SourcePiece.cbpReturn root phase exit key).moves.map
      (fun move => (root.phaseFrame phase.val).place move.1) := by
  have sites := fupZero_exit_cap_sites root phase exit lastPhase output
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact kind.elim
    · exact sites.2 column
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact sites.1
    · exact kind.elim
    · exact kind.elim

end

end Tile.Construction.Passes.Fup.ZeroExitCapGeometry

namespace Tile.Construction.Passes.Fup.ZeroExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem fupZero_exit_cap_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root (.fup 0)))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0)) need) := by
  obtain ⟨terminal, ht, final, phase, exit, key,
      hregistered, hpiece, hlast, hphase, houtput⟩ :=
    Tile.Construction.Passes.Fup.ZeroStopCover.fupZero_completed_predecessor
      (prevOf T c hc) reg edgeData after registered
      root column piece firstColumn firstIndex
  have inStrip : need ∈ strip (root.fupWord 0) (root.fupFrame 0) := by
    simpa only [needs] using member
  have listed : need.position ∈ final.source.moves.map (fun move => final.frame.place move.1) := by
    change need.position ∈ final.source.moves.map (fun move => final.source.frame.place move.1)
    rw [hpiece]
    exact Tile.Construction.Passes.Fup.ZeroExitCapGeometry.fupZero_exit_cap_return_mem
      root phase exit key hphase houtput need inStrip kind
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover.completed_dispatch_return_writer
      T terminal (hc ▸ ht) final hregistered root phase exit key hpiece hlast need.position listed
  have ha : history.rank a < history.rank c := lt_of_le_of_lt hle ht
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root (.fup 0) writer.source := by
    rw [hsource]
    exact ⟨rfl, rfl, hphase⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.fup 0)) need :=
    .dispatchPrevious root (.fup 0) need writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- Every exit/cap index of the unchanged actual FUP.0 needs, with its exact site. -/
theorem fupZero_exit_cap_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup 0))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.fup 0))).get i).kind with
      | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
      ((needs hcode hseed (.dispatch root (.fup 0))).get i)) :=
  fupZero_exit_cap_mem_cover T c hc reg edgeData after registered
    root column piece firstColumn firstIndex _ (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

end

end Tile.Construction.Passes.Fup.ZeroExitCapCover



end

-- source: Tile.Construction.Passes.Fup.FanReadCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanReadGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

/-- Both source origins recurse with the literal station shift (-32,0,0).
No origin formula, finite table, or valid-column arithmetic is assumed. -/
theorem fup_driver_origin_eq (parity : Bool) (n : Nat) :
    (Tile.Construction.Passes.Fup.All.fupDriver parity).origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0)
          ((Tile.Construction.Passes.Fup.All.fupDriver parity).origin n) =
        Position.translate (pos (-32) 0 0)
          ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

/-- The actual FUP station rebase is the unchanged strip's column origin. -/
theorem fup_stationOrigin_eq_columnOrigin (parity : Bool) (length column : Nat) :
    stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver parity) length column =
      columnOrigin length column := by
  simp only [columnOrigin, stationOrigin, fup_driver_origin_eq]

/-- The seam theorem's cell is the current strip's literal read guard,
shifted by the actual inter-generation vector. -/
theorem readGuard_shift (bit : Bool) :
    Tile.Construction.Passes.Fup.PieceGenerated.cellPos
        (Tile.Construction.Passes.Fup.SeamTables.shiftV (0, 17, 7)
          (Tile.Construction.Passes.Fup.Fup.readGuardCell bit)) =
      Position.translate (pos 0 17 7) (Tile.Construction.Passes.Delay.Driver.readGuard bit) := by
  cases bit <;> funext axis <;> fin_cases axis <;>
    simp [Tile.Construction.Passes.Fup.PieceGenerated.cellPos,
        Tile.Construction.Passes.Fup.PieceGenerated.pos,
      Tile.Construction.Passes.Fup.SeamTables.shiftV,
          Tile.Construction.Passes.Fup.Fup.readGuardCell,
          Tile.Construction.Passes.Delay.Driver.readGuard,
      Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

theorem translate_comm (a b p : Position 3) :
    Position.translate a (Position.translate b p) =
      Position.translate b (Position.translate a p) := by
  simp only [Position.translate]
  abel

/-- Membership in the full actual decoded and label-rendered previous
FUP station. Its index and raw bit are exactly those in SourcePiece.moves. -/
theorem fupStation_shifted_read_local_mem (root : Dispatch.Root) (previous : Fin 9)
    (column : Fin (root.fupWord previous).bits.length) :
    Position.translate
        (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity previous))
          (root.fupWord previous).bits.length column.val)
        (Position.translate (pos 0 17 7)
          (Tile.Construction.Passes.Delay.Driver.readGuard
            ((root.fupWord previous).bits[column.val]'column.isLt))) ∈
      (Dispatch.SourcePiece.fupStation root previous column).moves.map Prod.fst := by
  obtain ⟨entry, member, cell⟩ :=
    Tile.Construction.Passes.Fup.SeamTables.readGuard_placed previous (root.fupParity previous)
      ((root.fupWord previous).bits[column.val]'column.isLt)
  change _ ∈ (Dispatch.fupMoves root.side
      (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity previous))
        (root.fupWord previous).bits.length column.val)
      (Tile.Construction.Passes.Fup.Tables.stationTable previous (root.fupParity previous)
        ((root.fupWord previous).bits[column.val]'column.isLt))).map Prod.fst
  refine List.mem_map.mpr ⟨
    (Position.translate
      (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity previous))
        (root.fupWord previous).bits.length column.val)
      (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).1,
      Dispatch.fupTile root.side (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).2),
    List.mem_map.mpr ⟨entry, member, rfl⟩, ?_⟩
  change Position.translate _ (Tile.Construction.Passes.Fup.PieceGenerated.cellPos entry.cell) = _
  rw [cell, readGuard_shift]

/-- Move the seam shift outside the unchanged current column origin.
Only List.get notation is normalized; no bit is replaced or inferred. -/
theorem fupStation_read_local_mem (root : Dispatch.Root) (previous : Fin 9)
    (column : Fin (root.fupWord previous).bits.length) :
    Position.translate (pos 0 17 7)
        (Position.translate (columnOrigin (root.fupWord previous).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord previous).bits.get
              column))) ∈
      (Dispatch.SourcePiece.fupStation root previous column).moves.map Prod.fst := by
  have member := fupStation_shifted_read_local_mem root previous column
  rw [fup_stationOrigin_eq_columnOrigin] at member
  rw [translate_comm]
  simpa only [List.get_eq_getElem] using member

/-- Exact current-FUP read membership in the actual preceding station at
the same column. All FUP raw bit lists are definitionally the same list. -/
theorem fup_read_column_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1)
    (column : Fin (root.fupWord current).bits.length) :
    (root.fupFrame current).place
        (Position.translate (columnOrigin (root.fupWord current).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord current).bits.get
              column))) ∈
      (Dispatch.SourcePiece.fupStation root previous column).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  rw [Tile.Construction.Passes.Fup.HeadStopGeometry.fup_place_from_previous root previous current
      step]
  have member := fupStation_read_local_mem root previous column
  have placed := List.mem_map_of_mem (f := (root.fupFrame previous).place) member
  set_option backward.isDefEq.respectTransparency false in
  simpa only [List.map_map, Function.comp_def,
    Dispatch.Root.fupWord, Dispatch.Root.fanWord] using placed

/-- Exact FAN read membership in the actual FUP-eight station at the
same column. FAN's raw bits are definitionally the same previous list. -/
theorem fan_read_column_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8)
    (column : Fin root.fanWord.bits.length) :
    root.fanFrame.place
        (Position.translate (columnOrigin root.fanWord.bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard (root.fanWord.bits.get column))) ∈
      (Dispatch.SourcePiece.fupStation root previous column).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  rw [Tile.Construction.Passes.Fup.HeadStopGeometry.fan_place_from_previous root previous last]
  have member := fupStation_read_local_mem root previous column
  have placed := List.mem_map_of_mem (f := (root.fupFrame previous).place) member
  set_option backward.isDefEq.respectTransparency false in
  simpa only [List.map_map, Function.comp_def,
    Dispatch.Root.fupWord, Dispatch.Root.fanWord] using placed

/-- Every read in the unchanged current FUP strip belongs to its exact
previous same-column station. The Kind test only selects list constructors. -/
theorem fup_read_station_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1)
    (need : Need)
    (member : need ∈ strip (root.fupWord current) (root.fupFrame current))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    ∃ column : Fin (root.fupWord previous).bits.length,
      need.position ∈
        (Dispatch.SourcePiece.fupStation root previous column).moves.map
          (fun move => (root.fupFrame previous).place move.1) := by
  simp only [strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact ⟨column, fup_read_column_mem root previous current step column⟩
    · exact kind.elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact kind.elim

/-- Every read in the unchanged FAN strip belongs to its exact FUP-eight
same-column station. No FAN completion or new producer premise occurs. -/
theorem fan_read_station_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8)
    (need : Need) (member : need ∈ strip root.fanWord root.fanFrame)
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    ∃ column : Fin (root.fupWord previous).bits.length,
      need.position ∈
        (Dispatch.SourcePiece.fupStation root previous column).moves.map
          (fun move => (root.fupFrame previous).place move.1) := by
  simp only [strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact ⟨column, fan_read_column_mem root previous last column⟩
    · exact kind.elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact kind.elim

end

end Tile.Construction.Passes.Fup.FanReadGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem fupZeroSegment_join_prefix {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length) (zero : segment.val = 0)
    (join : Dispatch.PieceJoin source (.fupSegment root pass segment)) :
    source = .fupPrefix root pass := by
  cases join with
  | fupFirstSegment root pass segment first => rfl
  | fupSegment root pass previous current step => omega

theorem fupPrefix_join_station {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (join : Dispatch.PieceJoin source (.fupPrefix root pass)) :
    ∃ column : Fin (root.fupWord pass).bits.length,
      source = .fupStation root pass column ∧
      column.val + 1 = (root.fupWord pass).bits.length := by
  cases join with
  | fupReset root pass column last => exact ⟨column, rfl, last⟩

theorem fupStation_join_previous {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (positive : 0 < column.val)
    (join : Dispatch.PieceJoin source (.fupStation root pass column)) :
    ∃ previous : Fin (root.fupWord pass).bits.length,
      source = .fupStation root pass previous ∧ column.val = previous.val + 1 := by
  cases join with
  | cbpFup root phase last exit key output c first => omega
  | fupNext root pass previous current step => exact ⟨previous, rfl, step⟩
  | fupPass root previous current step c first => omega

theorem fupZeroSegment_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length) (zero : segment.val = 0)
    (piece : after.source = .fupSegment root pass segment)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fupSegment root pass segment ∨
      before.source = .fupPrefix root pass ∧
      before.index.val + 1 = before.source.moves.length := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    exact Or.inr ⟨fupZeroSegment_join_prefix root pass segment zero join, last⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fupPrefix_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (piece : after.source = .fupPrefix root pass)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fupPrefix root pass ∨
      ∃ column : Fin (root.fupWord pass).bits.length,
        before.source = .fupStation root pass column ∧
        before.index.val + 1 = before.source.moves.length ∧
        column.val + 1 = (root.fupWord pass).bits.length := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    obtain ⟨column, hsource, hcolumn⟩ := fupPrefix_join_station root pass join
    exact Or.inr ⟨column, hsource, last, hcolumn⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fupStation_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (positive : 0 < column.val)
    (piece : after.source = .fupStation root pass column)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fupStation root pass column ∨
      ∃ previous : Fin (root.fupWord pass).bits.length,
        before.source = .fupStation root pass previous ∧
        before.index.val + 1 = before.source.moves.length ∧
        column.val = previous.val + 1 := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    obtain ⟨previous, hsource, hstep⟩ := fupStation_join_previous root pass column positive join
    exact Or.inr ⟨previous, hsource, last, hstep⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The actual zero segment descends to its completed actual prefix.
Serial segment occurrences cannot invent or bypass the prefix seam. -/
theorem fupZeroSegment_completed_prefix {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9)
        (segment : Fin (root.fupWord pass).bits.length), segment.val = 0 →
        final.source = .fupSegment root pass segment →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fupPrefix root pass ∧
          before.index.val + 1 = before.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass segment hzero hpiece
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fupZeroSegment_predecessor root pass segment hzero hpiece successor with
          same | previous
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass segment hzero same
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩
        · obtain ⟨hsource, hlast⟩ := previous
          exact ⟨parent, hpN, before, hp, hparent, hsource, hlast⟩

/-- The actual prefix descends to the completed last forward station. -/
theorem fupPrefix_last_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9), final.source = .fupPrefix root pass →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence) (column : Fin (root.fupWord pass).bits.length),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fupStation root pass column ∧
          before.index.val + 1 = before.source.moves.length ∧
          column.val + 1 = (root.fupWord pass).bits.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass hpiece
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fupPrefix_predecessor root pass hpiece successor with same | previous
        · obtain ⟨a, ha, writer, column, hlt, hreg, hsource, hlast, hcolumn⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass same
          exact ⟨a, ha, writer, column, lt_trans hlt hp, hreg, hsource, hlast, hcolumn⟩
        · obtain ⟨column, hsource, hlast, hcolumn⟩ := previous
          exact ⟨parent, hpN, before, column, hp, hparent, hsource, hlast, hcolumn⟩

/-- Every strictly earlier column index has an actual completed ancestor.
Serial edges preserve the current column; column joins supply completion. -/
theorem fupStation_earlier_column {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9)
        (column target : Fin (root.fupWord pass).bits.length),
        final.source = .fupStation root pass column → target.val < column.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fupStation root pass target ∧
          before.index.val + 1 = before.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass column target hpiece htarget
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fupStation_predecessor root pass column (by omega) hpiece successor with
          same | previous
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass column target same htarget
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩
        · obtain ⟨previous, hsource, hlast, hstep⟩ := previous
          by_cases equal : target.val = previous.val
          · have indexEqual : target = previous := Fin.ext equal
            subst target
            exact ⟨parent, hpN, before, hp, hparent, hsource, hlast⟩
          · have targetBefore : target.val < previous.val := by omega
            obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
              ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
                root pass previous target hsource targetBefore
            exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩

/-- Every requested previous-pass station is an actual completed source
strictly before the actual head. The route passes through segment zero,
the prefix reset, and the last station; it assumes no station presence. -/
theorem fupHead_completed_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (pass : Fin 9) (piece : final.source = .fupHead root pass)
    (target : Fin (root.fupWord pass).bits.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (before : Dispatch.Occurrence),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .dispatch before ∧
      before.source = .fupStation root pass target ∧
      before.index.val + 1 = before.source.moves.length := by
  have positive : 0 < (root.fupWord pass).bits.length := by
    have targetBound := target.isLt
    omega
  let zeroSegment : Fin (root.fupWord pass).bits.length := ⟨0, positive⟩
  obtain ⟨segmentEnd, hsegmentN, segmentSource, hsegmentRank, hsegmentReg,
      hsegmentPiece, hsegmentLast⟩ :=
    Tile.Construction.Passes.Fup.FanExitCapCover.fupHead_completed_segment T terminal ht final
        registered
      root pass piece zeroSegment
  obtain ⟨resetEnd, hresetN, resetSource, hresetRank, hresetReg, hresetPiece, hresetLast⟩ :=
    fupZeroSegment_completed_prefix T (history.rank segmentEnd) segmentEnd hsegmentN rfl
      segmentSource hsegmentReg root pass zeroSegment rfl hsegmentPiece
  obtain ⟨last, hlastN, lastSource, column, hlastRank, hlastReg,
      hlastPiece, hlastSlot, hlastColumn⟩ :=
    fupPrefix_last_station T (history.rank resetEnd) resetEnd hresetN rfl resetSource
      hresetReg root pass hresetPiece
  have lastBeforeHead : history.rank last < history.rank terminal :=
    lt_trans hlastRank (lt_trans hresetRank hsegmentRank)
  by_cases equal : target.val = column.val
  · have indexEqual : target = column := Fin.ext equal
    subst target
    exact ⟨last, hlastN, lastSource, lastBeforeHead, hlastReg, hlastPiece, hlastSlot⟩
  · have targetBefore : target.val < column.val := by
      have targetBound := target.isLt
      omega
    obtain ⟨a, ha, before, hlt, hreg, hsource, hslot⟩ :=
      fupStation_earlier_column T (history.rank last) last hlastN rfl lastSource hlastReg
        root pass column target hlastPiece targetBefore
    exact ⟨a, ha, before, lt_trans hlt lastBeforeHead, hreg, hsource, hslot⟩

end

end Tile.Construction.Passes.Fup.FanReadCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.BlockedOccupied

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A nonempty prior within a FUP station can only descend through a serial
edge in that exact same source. Pending refinements only target CBP stations. -/
theorem fupStation_prior_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (station : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass station)
    (q : Position 3)
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
      (hseed := hseed) after).prior)
    (edge : Dispatch.SourceSuccessor before after) : before.source = after.source := by
  change q ∈ (after.source.moves.take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact source
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [first] at hq
    exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

/-- Literal earlier writer in the exact registered FUP station, obtained by
strong rank descent through existing Tower EdgeData and dispatch_prior_step. -/
theorem fupStation_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9)
        (station : Fin (root.fupWord pass).bits.length),
        final.source = .fupStation root pass station →
        ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
            (hseed := hseed) final).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (writer : Dispatch.Occurrence),
            history.rank a < history.rank terminal ∧
            (T.1 a ha).source = .dispatch writer ∧
            writer.source = .fupStation root pass station ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass station hpiece q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        have hsame := fupStation_prior_source root pass station hpiece q hq successor
        have hbefore := hsame.trans hpiece
        rcases dispatch_prior_step successor hq with hprior | hsite
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hposition⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass station hbefore q hprior
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hposition⟩
        · exact ⟨parent, hpN, before, hp, hparent, hbefore, hsite.symm⟩

/-- Every listed cell of the actual completed station has a registered writer
in that same station no later than its terminal. No assumed presence is used
by the final entry adapters: their listed-cell proof comes from the source. -/
theorem completed_fupStation_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (pass : Fin 9)
    (station : Fin (root.fupWord pass).bits.length)
    (piece : final.source = .fupStation root pass station)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = .fupStation root pass station ∧ writer.position = q := by
  have hprefix : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt hprefix with hprior | hcurrent
  · obtain ⟨a, ha, writer, hlt, hreg, hsource, hsite⟩ :=
      fupStation_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root pass station piece q hprior
    exact ⟨a, ha, writer, hlt.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, le_rfl, registered, piece, hcurrent.symm⟩

end

end Tile.Construction.Passes.Fup.FanReadCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem fup_read_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (need : Need)
    (member : need ∈ needs hcode hseed (.dispatch root (.fup current)))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current)) need) := by
  obtain ⟨head, hhead, headSource, previous, hheadReg, hheadPiece, hheadLast, hstep⟩ :=
    Tile.Construction.Passes.Fup.FanStopCover.fup_completed_head_predecessor
      (prevOf T c hc) reg edgeData after registered
      root current column piece nonzero firstColumn firstIndex
  have inStrip : need ∈ strip (root.fupWord current) (root.fupFrame current) := by
    simpa only [needs] using member
  obtain ⟨station, atStation⟩ :=
    Tile.Construction.Passes.Fup.FanReadGeometry.fup_read_station_mem
      root previous current hstep need inStrip kind
  obtain ⟨terminal, htN, final, hstationRank, hregistered, hpiece, hlast⟩ :=
    fupHead_completed_station T head (hc ▸ hhead) headSource hheadReg
      root previous hheadPiece station
  have listed : need.position ∈ final.source.moves.map (fun m => final.frame.place m.1) := by
    change need.position ∈ final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact atStation
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupStation_writer T terminal htN final hregistered
      root previous station hpiece hlast need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt hle (lt_trans hstationRank hhead)
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root (.fup current) writer.source := by
    rw [hsource]
    exact ⟨rfl, hstep.symm⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.fup current)) need :=
    .dispatchPrevious root (.fup current) need writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

theorem fan_read_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root .fan))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan) need) := by
  obtain ⟨head, hhead, headSource, previous, hheadReg, hheadPiece, hheadLast, hpass⟩ :=
    Tile.Construction.Passes.Fup.FanStopCover.fan_completed_head_predecessor
      (prevOf T c hc) reg edgeData after registered root column piece firstColumn firstIndex
  have inStrip : need ∈ strip root.fanWord root.fanFrame := by
    simpa only [needs] using member
  obtain ⟨station, atStation⟩ :=
    Tile.Construction.Passes.Fup.FanReadGeometry.fan_read_station_mem
      root previous hpass need inStrip kind
  obtain ⟨terminal, htN, final, hstationRank, hregistered, hpiece, hlast⟩ :=
    fupHead_completed_station T head (hc ▸ hhead) headSource hheadReg
      root previous hheadPiece station
  have listed : need.position ∈ final.source.moves.map (fun m => final.frame.place m.1) := by
    change need.position ∈ final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact atStation
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupStation_writer T terminal htN final hregistered
      root previous station hpiece hlast need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt hle (lt_trans hstationRank hhead)
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root .fan writer.source := by
    rw [hsource]
    exact ⟨rfl, hpass⟩
  let recipe : Recipe code hcode hseed (.dispatch root .fan) need :=
    .dispatchPrevious root .fan need writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- Every actual indexed later-FUP read need, unchanged. -/
theorem fup_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup current))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.fup current))).get i).kind with
      | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ((needs hcode hseed (.dispatch root (.fup current))).get i)) := by
  exact fup_read_mem_cover T c hc reg edgeData after registered
    root current column piece nonzero firstColumn firstIndex _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

/-- Every actual indexed FAN read need, unchanged. -/
theorem fan_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length)
    (kind : match ((needs hcode hseed (.dispatch root .fan)).get i).kind with
      | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  exact fan_read_mem_cover T c hc reg edgeData after registered
    root column piece firstColumn firstIndex _ (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

end

end Tile.Construction.Passes.Fup.FanReadCover



end

-- source: Tile.Construction.Probe.EntryCover
section

set_option autoImplicit false

namespace Tile.Construction.Probe.EntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.EntryAncestry (RBefore rPhase entry_receiver_seen)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A cell of the numeric PROBE row schedule is the site of an actual PROBE role. -/
theorem probe_role_of_numeric (ctx : ReceiverContext code) (row : Fin (ctx.height+1))
    (point : Position 3)
    (hp : point ∈ ((Tile.Construction.Probe.RowFrame.rowDriver ctx.C ctx.M ctx.fields.ds
        row.val).passSchedule
      Tile.Construction.Native.ProbeTailLawU.refP5 Tile.Construction.Prefix.Q6serGen.pInitial
        (true :: Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val)).map
            (·.position)) :
    ∃ i : Fin (ctx.probeMoves hcode hseed row).length,
      ((ctx.probeMoves hcode hseed row).get i).1 = ctx.place point := by
  rw [← Tile.Construction.Probe.TailSchedule.rowSchedule_positions (simulator code hcode hseed)
      Tile.Construction.Native.ProbeTailLawU.refP5
    ctx.side] at hp
  obtain ⟨pl, hpl, hpos⟩ := List.mem_map.mp hp
  have hm : (ctx.place pl.position, pl.tile) ∈ ctx.probeMoves hcode hseed row := by
    unfold ReceiverContext.probeMoves
    exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, hpos]⟩

/-- A cell of the numeric reset schedule of a row is the site of an actual RESET role. -/
theorem reset_role_of_numeric (ctx : ReceiverContext code) (row : Fin ctx.height)
    (point : Position 3)
    (hp : point ∈ (Tile.Construction.Probe.RowLedger.resetScheduleAt
        Tile.Construction.Native.ProbeTailLawU.refP5
      (Tile.Construction.Probe.RowFrame.rowOffset ctx.C ctx.M ctx.fields.ds row.val)
      (Tile.Construction.Probe.RowFrame.rowParity row.val)
      (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val).length).map (·.position)) :
    ∃ i : Fin (ctx.resetMoves hcode hseed row).length,
      ((ctx.resetMoves hcode hseed row).get i).1 = ctx.place point := by
  rw [← Tile.Construction.Probe.TailSim.resetScheduleAtS_positions (simulator code hcode hseed)
      Tile.Construction.Native.ProbeTailLawU.refP5 _
    ctx.side] at hp
  obtain ⟨pl, hpl, hpos⟩ := List.mem_map.mp hp
  have hm : (ctx.place pl.position, pl.tile) ∈ ctx.resetMoves hcode hseed row := by
    unfold ReceiverContext.resetMoves
    exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, hpos]⟩

/-- Every occupied need of PROBE row `k + 1` is a cell of an actual PROBE role of row `k` or
an actual RESET role of row `k`. -/
theorem probe_succ_point (ctx : ReceiverContext code) (row : Fin (ctx.height+1)) (k : Nat)
    (hk : row.val = k+1) (point : Position 3)
    (hp : point ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS ctx.side ctx.C ctx.M
        ctx.fields.ds row.val).cutOccupied
      Tile.Construction.Prefix.ProbeState.State.head true
          (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val)) :
    (∃ i : Fin (ctx.probeMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).length,
      ((ctx.probeMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).get i).1 = ctx.place point) ∨
    (∃ i : Fin (ctx.resetMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).length,
      ((ctx.resetMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).get i).1 =
        ctx.place point) := by
  have hds : ctx.fields.ds ≠ [] := ctx.fields.digits_nonempty
  have hkv : k < Tile.Construction.Probe.Word.val ctx.fields.ds := by
    rw [Tile.Construction.Intake.Sites.height_val]
    have := row.isLt
    omega
  rw [hk] at hp
  have hq : point ∈ (Tile.Construction.Probe.RowFrame.rowDriver ctx.C ctx.M ctx.fields.ds
      (k+1)).cutOccupied
      Tile.Construction.Prefix.Q6serGen.pInitial true (Tile.Construction.Probe.RowFrame.probeTail
          ctx.fields.ds (k+1)) := by
    exact Eq.mp (congrArg (fun X => point ∈ X)
      ((Tile.Construction.Probe.TailSim.rowSim ctx.side ctx.C ctx.M ctx.fields.ds
          (k+1)).cutOccupied_eq
        Tile.Construction.Prefix.Q6serGen.pInitial true (Tile.Construction.Probe.RowFrame.probeTail
            ctx.fields.ds (k+1)))) hp
  rcases Finset.mem_union.mp (Tile.Construction.Probe.RowProducers.successor_occupied_has_producer
      Tile.Construction.Native.ProbeTailLawU.refP5
      ctx.C ctx.M ctx.fields.ds hds k hkv hq) with h | h
  · left
    simp only [Tile.Construction.Probe.RowLedger.probeEffect,
        Tile.Construction.Passes.Driver.Driver.passCells, List.mem_toFinset] at h
    exact probe_role_of_numeric ctx ⟨k, by have := row.isLt; omega⟩ point h
  · right
    simp only [Tile.Construction.Probe.RowLedger.resetEffectAt,
        Tile.Construction.Probe.RowLedger.scheduleEffect,
      List.mem_toFinset] at h
    exact reset_role_of_numeric ctx ⟨k, by have := row.isLt; omega⟩ point h

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A permitted earlier receiver role at the need site is an actual recipe whose writer is
registered strictly before the entry. -/
theorem receiver_cover_of_before {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (R : ReceiverRole hcode hseed ctx)
    (hreg : reg.source = .receiver ctx R) (phase : ReceiverPhase ctx) (need : Need)
    (R' : ReceiverRole hcode hseed ctx) (hallowed : receiverWriter phase R')
    (hbefore : RBefore R' R) (hsite : R'.move.1 = need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx phase) need) := by
  obtain ⟨a, ha, hs⟩ := entry_receiver_seen T c hc reg hedge R hreg R' hbefore
  exact ⟨{ recipe := .receiver ctx phase need R' hallowed hsite
           writer := fun s hs' => by
             change some (AuthSource.receiver ctx R') = some s at hs'
             cases hs'
             exact ⟨a, ha, hs⟩
           auxiliary := fun s hs' => by
             change s ∈ ([] : List (AuthSource code hcode hseed)) at hs'
             simp only [List.not_mem_nil] at hs' }⟩

/-- **Every PROBE-row need of an actual PROBE registration has an actual source recipe**,
with the unchanged need index. -/
theorem probe_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (row : Fin (ctx.height+1))
    (index : Fin (ctx.probeMoves hcode hseed row).length)
    (hreg : reg.source = .receiver ctx (.probe row index))
    (i : Fin (needs hcode hseed (.receiver ctx (.probe row))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx (.probe row))
      ((needs hcode hseed (.receiver ctx (.probe row))).get i)) := by
  have member := List.get_mem (needs hcode hseed (.receiver ctx (.probe row))) i
  generalize (needs hcode hseed (.receiver ctx (.probe row))).get i = need at member ⊢
  have listed : need ∈ ((Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS ctx.side ctx.C ctx.M
      ctx.fields.ds
      row.val).cutOccupied Tile.Construction.Prefix.ProbeState.State.head true
        (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val)).toList.map
          (fun point => (⟨.cut, ctx.place point⟩ : Need)) := by
    simpa only [needs, receiverNeeds] using member
  obtain ⟨point, hpoint, rfl⟩ := List.mem_map.mp listed
  have hp := Finset.mem_toList.mp hpoint
  rcases Nat.eq_zero_or_pos row.val with h0 | hpos
  · rcases probe_zero_point (hcode := hcode) (hseed := hseed) ctx row h0 point hp with ⟨col, j, hj⟩ | ⟨j, hj⟩
    · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.q6 col j)
        (show row.val = 0 from h0) (Or.inl (by simp only [rPhase]; omega)) hj
    · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.chain j)
        (show row.val = 0 from h0) (Or.inl (by simp only [rPhase]; omega)) hj
  · obtain ⟨k, hk⟩ : ∃ k, row.val = k + 1 := ⟨row.val - 1, by omega⟩
    rcases probe_succ_point ctx row k hk point hp with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.probe _ j)
        (show k + 1 = row.val by omega) (Or.inl (by simp only [rPhase]; omega)) hj
    · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.reset _ j)
        (show k + 1 = row.val by omega) (Or.inl (by simp only [rPhase]; omega)) hj

end

end Tile.Construction.Probe.EntryCover



end

-- source: Tile.Construction.Select.EntryRecipeCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.EntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length=1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The five original strip tags exclude receiver-cut needs. -/
theorem strip_not_cut (word : WordVersion) (frame : NativeFrame) {need : Need}
    (member : need∈strip word frame) : need.kind≠.cut := by
  intro kind
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column,_,here⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl <;> cases kind
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> cases kind

end

end Tile.Construction.Select.EntryRecipeCover



end

-- source: Tile.Construction.Reset.EntryCover
section

set_option autoImplicit false

namespace Tile.Construction.Reset.EntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.EntryAncestry (RBefore rPhase)

open Tile.Construction.Probe.EntryCover

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Every RESET-row need of an actual RESET registration has an actual source recipe**,
with the unchanged need index. -/
theorem reset_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (row : Fin ctx.height)
    (index : Fin (ctx.resetMoves hcode hseed row).length)
    (hreg : reg.source = .receiver ctx (.reset row index))
    (i : Fin (needs hcode hseed (.receiver ctx (.reset row))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx (.reset row))
      ((needs hcode hseed (.receiver ctx (.reset row))).get i)) := by
  have member := List.get_mem (needs hcode hseed (.receiver ctx (.reset row))) i
  generalize (needs hcode hseed (.receiver ctx (.reset row))).get i = need at member ⊢
  have listed : need ∈ (resetSites ctx row).map (fun point => (⟨.cut, point⟩ : Need)) := by
    simpa only [needs, receiverNeeds] using member
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp listed
  rcases reset_point (hcode := hcode) (hseed := hseed) ctx row q hq with
    ⟨j, hj⟩ | ⟨k, hk, j, hj⟩ | ⟨h0, col, j, hj⟩
  · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.probe _ j)
      (show row.val = row.val from rfl) (Or.inl (by simp only [rPhase]; omega)) hj
  · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.reset _ j)
      (show k + 1 = row.val by omega) (Or.inl (by simp only [rPhase]; omega)) hj
  · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.q6 col j)
      (show row.val = 0 from h0) (Or.inl (by simp only [rPhase]; omega)) hj

end

end Tile.Construction.Reset.EntryCover



end

-- source: Tile.Construction.Passes.Fup.ZeroEntryRecipeCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ZeroEntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every unchanged FUP.0 need has its actual earlier source recipe.
The original entry predicate supplies the zero column and source index. -/
theorem fupZero_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (entry : IsEntry reg.source)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (i : Fin (needs hcode hseed (.dispatch root (.fup 0))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
      ((needs hcode hseed (.dispatch root (.fup 0))).get i)) := by
  have first : column.val = 0 ∧ after.index.val = 0 := by
    simpa only [registered, IsEntry, piece] using entry
  cases kind : ((needs hcode hseed (.dispatch root (.fup 0))).get i).kind with
  | read k bit =>
    exact Tile.Construction.Passes.Fup.ZeroReadCover.fupZero_read_branch T c hc reg edge after
        registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | exit k final =>
    exact Tile.Construction.Passes.Fup.ZeroExitCapCover.fupZero_exit_cap_branch T c hc reg edge
        after registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | cap =>
    exact Tile.Construction.Passes.Fup.ZeroExitCapCover.fupZero_exit_cap_branch T c hc reg edge
        after registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | stop =>
    exact Tile.Construction.Passes.Fup.ZeroStopCover.fupZero_stop_branch T c hc reg edge after
        registered
      root column piece first.1 first.2 i kind
  | parent =>
    exact Tile.Construction.Passes.Fup.FanParentCover.fup_parent_branch (prevOf T c hc) reg edge
      after registered root 0 column piece first.1 first.2 i kind
  | cut =>
    have member := List.get_mem (needs hcode hseed (.dispatch root (.fup 0))) i
    have inStrip : (needs hcode hseed (.dispatch root (.fup 0))).get i ∈
        strip (root.fupWord 0) (root.fupFrame 0) := by
      simpa only [needs] using member
    exact False.elim (Tile.Construction.Select.EntryRecipeCover.strip_not_cut _ _ inStrip kind)

end

end Tile.Construction.Passes.Fup.ZeroEntryRecipeCover



end

-- source: Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length=1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- All five need kinds of an actual nonzero CBP entry. The original
entry predicate supplies its zero column and source index internally. -/
theorem nonzero_cbp_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source=.dispatch after)
    (entry : IsEntry reg.source)
    (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (piece : after.source=.cbpStation root phase column trace)
    (nonzero : phase.val≠0)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  have first : column.val=0 ∧ after.index.val=0 := by
    simpa only [registered,IsEntry,piece] using entry
  cases kind : ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind with
  | read k bit =>
    exact Tile.Construction.Passes.Cbp.NonzeroCbpReadCover.nonzero_cbp_read_branch T c hc reg edge
        after registered
      root phase column trace piece nonzero first.1 first.2 i (by rw [kind]; trivial)
  | exit k final =>
    exact Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover.nonzero_cbp_return_branch T c hc reg
        edge after registered
      root phase column trace piece nonzero first.1 first.2 i (by rw [kind]; trivial)
  | cap =>
    exact Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover.nonzero_cbp_return_branch T c hc reg
        edge after registered
      root phase column trace piece nonzero first.1 first.2 i (by rw [kind]; trivial)
  | stop =>
    exact Tile.Construction.Passes.Cbp.NonzeroCbpReturnCover.nonzero_cbp_return_branch T c hc reg
        edge after registered
      root phase column trace piece nonzero first.1 first.2 i (by rw [kind]; trivial)
  | parent =>
    exact Tile.Construction.Passes.Cbp.NonzeroCbpParentCover.cbp_nonzero_parent_branch
        (prevOf T c hc) reg edge
      after registered root phase column trace piece nonzero first.1 first.2 i kind
  | cut =>
    have member := List.get_mem (needs hcode hseed (.dispatch root (.cbp phase))) i
    have inStrip : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
        strip (root.phaseWord phase.val) (root.phaseFrame phase.val) := by
      simpa only [needs] using member
    exact False.elim (Tile.Construction.Select.EntryRecipeCover.strip_not_cut _ _ inStrip kind)

/-- The complete nonzero CBP family in the original EntryRecipeCover
binders. Its actual source is recovered from stage and entry, and the
whole dependent needs family is transported along the exact stage equality. -/
theorem nonzero_cbp_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source)
    (root : Dispatch.Root) (phase : Fin (root.content.n+1)) (nonzero : phase.val≠0)
    (hstage : stage reg.source=some (.dispatch root (.cbp phase)))
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  have tag := congrArg (fun target : Option (Stage code) => match target with
    | some (.dispatch _ (.cbp _)) => true | _ => false) hstage
  cases registered : reg.source with
  | dispatch after =>
    cases hs : after.source
    case cbpStation actualRoot actualPhase column trace =>
      have same : (Stage.dispatch actualRoot (.cbp actualPhase) : Stage code)=
          .dispatch root (.cbp phase) := by
        simpa only [registered,stage_dispatch,hs,dStage,Option.some.injEq] using hstage
      have phaseNumber := congrArg (fun target : Stage code => match target with
        | .dispatch _ (.cbp p) => p.val | _ => 0) same
      change actualPhase.val=phase.val at phaseNumber
      have actualNonzero : actualPhase.val≠0 := by omega
      have actualCover := nonzero_cbp_entry_cover T c hc reg edge after registered entry
        actualRoot actualPhase column trace hs actualNonzero
      have transport := congrArg (fun target : Stage code =>
        ∀ j : Fin (needs hcode hseed target).length,
          Nonempty (SourceCover (prevOf T c hc) target ((needs hcode hseed target).get j))) same
      exact (Eq.mp transport actualCover) i
    all_goals simp only [registered,IsEntry,hs] at entry
    all_goals simp [registered,stage_dispatch,hs,dStage] at tag
  | receiver context role => cases role <;> simp [registered,stage] at hstage
  | selectStation after choice => simp [registered,stage] at hstage
  | selectReturn after choice => simp [registered,stage] at hstage
  | outgoing after => simp [registered,stage] at hstage

end

end Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover



end

-- source: Tile.Construction.Passes.Fup.FanEntryRecipeCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanEntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- All unchanged need kinds for all nine actual FUP passes. The zero
pass uses its complete family; later passes retain their actual previous
head and station writers through the checked branch producers. -/
theorem fup_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (entry : IsEntry reg.source)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (i : Fin (needs hcode hseed (.dispatch root (.fup current))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ((needs hcode hseed (.dispatch root (.fup current))).get i)) := by
  by_cases zero : current.val = 0
  · have passZero : current = 0 := Fin.ext zero
    subst current
    exact Tile.Construction.Passes.Fup.ZeroEntryRecipeCover.fupZero_entry_cover T c hc reg edge
      after registered entry root column piece i
  · have first : column.val = 0 ∧ after.index.val = 0 := by
      simpa only [registered, IsEntry, piece] using entry
    cases kind : ((needs hcode hseed (.dispatch root (.fup current))).get i).kind with
    | read k bit =>
      exact Tile.Construction.Passes.Fup.FanReadCover.fup_read_branch T c hc reg edge after
          registered
        root current column piece zero first.1 first.2 i (by rw [kind]; trivial)
    | exit k final =>
      exact Tile.Construction.Passes.Fup.FanExitCapCover.fup_exit_cap_branch T c hc reg edge after
          registered
        root current column piece zero first.1 first.2 i (by rw [kind]; trivial)
    | cap =>
      exact Tile.Construction.Passes.Fup.FanExitCapCover.fup_exit_cap_branch T c hc reg edge after
          registered
        root current column piece zero first.1 first.2 i (by rw [kind]; trivial)
    | stop =>
      exact Tile.Construction.Passes.Fup.FanStopCover.fup_stop_branch T c hc reg edge after
          registered
        root current column piece zero first.1 first.2 i kind
    | parent =>
      exact Tile.Construction.Passes.Fup.FanParentCover.fup_parent_branch (prevOf T c hc) reg edge
        after registered root current column piece first.1 first.2 i kind
    | cut =>
      have member := List.get_mem (needs hcode hseed (.dispatch root (.fup current))) i
      have inStrip : (needs hcode hseed (.dispatch root (.fup current))).get i ∈
          strip (root.fupWord current) (root.fupFrame current) := by
        simpa only [needs] using member
      exact False.elim (Tile.Construction.Select.EntryRecipeCover.strip_not_cut _ _ inStrip kind)

/-- Every unchanged FAN need is supplied by the actual previous FUP-eight
writer or the actual raw parent, with no assumed source-cover receipt. -/
theorem fan_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (entry : IsEntry reg.source)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  have first : column.val = 0 ∧ after.index.val = 0 := by
    simpa only [registered, IsEntry, piece] using entry
  cases kind : ((needs hcode hseed (.dispatch root .fan)).get i).kind with
  | read k bit =>
    exact Tile.Construction.Passes.Fup.FanReadCover.fan_read_branch T c hc reg edge after registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | exit k final =>
    exact Tile.Construction.Passes.Fup.FanExitCapCover.fan_exit_cap_branch T c hc reg edge after
        registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | cap =>
    exact Tile.Construction.Passes.Fup.FanExitCapCover.fan_exit_cap_branch T c hc reg edge after
        registered
      root column piece first.1 first.2 i (by rw [kind]; trivial)
  | stop =>
    exact Tile.Construction.Passes.Fup.FanStopCover.fan_stop_branch T c hc reg edge after registered
      root column piece first.1 first.2 i kind
  | parent =>
    exact Tile.Construction.Passes.Fup.FanParentCover.fan_parent_branch (prevOf T c hc) reg edge
      after registered root column piece first.1 first.2 i kind
  | cut =>
    have member := List.get_mem (needs hcode hseed (.dispatch root .fan)) i
    have inStrip : (needs hcode hseed (.dispatch root .fan)).get i ∈
        strip root.fanWord root.fanFrame := by
      simpa only [needs] using member
    exact False.elim (Tile.Construction.Select.EntryRecipeCover.strip_not_cut _ _ inStrip kind)

/-- The complete FUP family for every pass, in the original stage/entry
binders. The exact stage equality transports the entire dependent needs
family, preserving the caller's original index and actual source root. -/
theorem fup_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source) (root : Dispatch.Root) (current : Fin 9)
    (hstage : stage reg.source = some (.dispatch root (.fup current)))
    (i : Fin (needs hcode hseed (.dispatch root (.fup current))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ((needs hcode hseed (.dispatch root (.fup current))).get i)) := by
  have tag := congrArg (fun target : Option (Stage code) => match target with
    | some (.dispatch _ (.fup _)) => true | _ => false) hstage
  cases registered : reg.source with
  | dispatch after =>
    cases hs : after.source
    case fupStation actualRoot actualPass column =>
      have same : (Stage.dispatch actualRoot (.fup actualPass) : Stage code) =
          .dispatch root (.fup current) := by
        simpa only [registered, stage_dispatch, hs, dStage, Option.some.injEq] using hstage
      have actualCover := fup_entry_cover T c hc reg edge
        after registered entry actualRoot actualPass column hs
      have transport := congrArg (fun target : Stage code =>
        ∀ j : Fin (needs hcode hseed target).length,
          Nonempty (SourceCover (prevOf T c hc) target ((needs hcode hseed target).get j))) same
      exact (Eq.mp transport actualCover) i
    all_goals simp only [registered, IsEntry, hs] at entry
    all_goals simp [registered, stage_dispatch, hs, dStage] at tag
  | receiver context role => cases role <;> simp [registered, stage] at tag
  | selectStation after choice => simp [registered, stage] at tag
  | selectReturn after choice => simp [registered, stage] at tag
  | outgoing after => simp [registered, stage] at tag

/-- The complete FAN family in the original EntryRecipeCover binders. -/
theorem fan_family_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source) (root : Dispatch.Root)
    (hstage : stage reg.source = some (.dispatch root .fan))
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  have tag := congrArg (fun target : Option (Stage code) => match target with
    | some (.dispatch _ .fan) => true | _ => false) hstage
  cases registered : reg.source with
  | dispatch after =>
    cases hs : after.source
    case fanStation actualRoot column =>
      have same : (Stage.dispatch actualRoot .fan : Stage code) = .dispatch root .fan := by
        simpa only [registered, stage_dispatch, hs, dStage, Option.some.injEq] using hstage
      have actualCover := fan_entry_cover T c hc reg edge
        after registered entry actualRoot column hs
      have transport := congrArg (fun target : Stage code =>
        ∀ j : Fin (needs hcode hseed target).length,
          Nonempty (SourceCover (prevOf T c hc) target ((needs hcode hseed target).get j))) same
      exact (Eq.mp transport actualCover) i
    all_goals simp only [registered, IsEntry, hs] at entry
    all_goals simp [registered, stage_dispatch, hs, dStage] at tag
  | receiver context role => cases role <;> simp [registered, stage] at tag
  | selectStation after choice => simp [registered, stage] at tag
  | selectReturn after choice => simp [registered, stage] at tag
  | outgoing after => simp [registered, stage] at tag

end

end Tile.Construction.Passes.Fup.FanEntryRecipeCover



end

-- source: Tile.Construction.Return.EntryRecipeCover
section

set_option autoImplicit false

namespace Tile.Construction.Return.EntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

/-- **EntryRecipeCover**, unconditionally. -/
theorem entryRecipeCover_proof (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Tile.Construction.Passes.Cbp.MaterialStep.EntryRecipeCover code
        hcode hseed := by
  intro source history raw n T c hc reg hedge hselected entry target hstage i
  have hst := hstage
  cases hs : reg.source with
  | receiver ctx role =>
    rw [hs] at hstage
    have e := entry
    rw [hs] at e
    cases role with
    | q6 column index =>
      have h : (Stage.receiver ctx .q6 : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Prefix.EntryRecipeCover.q6_family_cover T c hc reg hedge entry ctx hst
          i
    | chain index =>
      have h : (Stage.receiver ctx .chain : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Chain.EntryCover.chain_entry_cover T c hc reg hedge ctx index hs e i
    | probe row index =>
      have h : (Stage.receiver ctx (.probe row) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Probe.EntryCover.probe_entry_cover T c hc reg hedge ctx row index hs i
    | reset row index =>
      have h : (Stage.receiver ctx (.reset row) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Reset.EntryCover.reset_entry_cover T c hc reg hedge ctx row index hs i
    | ret index =>
      have h : (Stage.receiver ctx .ret : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Return.RetEntryCover.ret_entry_cover T c hc reg hedge ctx index hs i
    | cd index =>
      have h : (Stage.receiver ctx .cd : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Return.CdEntryCover.cd_entry_cover T c hc reg hedge ctx index hs i
    | apex index => simp [stage] at hstage
    | claim => simp [stage] at hstage
  | selectStation role choice =>
    rw [hs] at hstage
    have h : (Stage.select ⟨role.word, role.side, role.odd, role.frame, role.frame_eq⟩ :
      Stage code) = target := Option.some.inj hstage
    subst h
    exact Tile.Construction.Select.EntryRecipeCover.select_family_cover T c hc reg hedge entry _ hst
        i
  | selectReturn role choice =>
    rw [hs] at hstage
    have h : (Stage.select ⟨role.word, role.side, role.odd, role.frame, role.frame_eq⟩ :
      Stage code) = target := Option.some.inj hstage
    subst h
    exact Tile.Construction.Select.EntryRecipeCover.select_family_cover T c hc reg hedge entry _ hst
        i
  | dispatch role =>
    rw [hs, stage_dispatch] at hstage
    cases hsrc : role.source with
    | cbpStation root phase column trace =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.cbp phase) : Stage code) = target := Option.some.inj hstage
      subst h
      by_cases zero : phase.val = 0
      · exact Tile.Construction.Select.PhaseZeroEntryRecipeCover.phaseZero_family_cover T c hc reg
          hselected root
          phase zero hst i
      · exact Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover.nonzero_cbp_family_cover T c
          hc reg hedge entry
          root phase zero hst i
    | cbpExtra root phase exit key =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.cbp phase) : Stage code) = target := Option.some.inj hstage
      subst h
      by_cases zero : phase.val = 0
      · exact Tile.Construction.Select.PhaseZeroEntryRecipeCover.phaseZero_family_cover T c hc reg
          hselected root
          phase zero hst i
      · exact Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover.nonzero_cbp_family_cover T c
          hc reg hedge entry
          root phase zero hst i
    | cbpReturn root phase exit key =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.cbp phase) : Stage code) = target := Option.some.inj hstage
      subst h
      by_cases zero : phase.val = 0
      · exact Tile.Construction.Select.PhaseZeroEntryRecipeCover.phaseZero_family_cover T c hc reg
          hselected root
          phase zero hst i
      · exact Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover.nonzero_cbp_family_cover T c
          hc reg hedge entry
          root phase zero hst i
    | fupStation root pass column =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fup_family_cover T c hc reg hedge entry
          root pass hst i
    | fupPrefix root pass =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fup_family_cover T c hc reg hedge entry
          root pass hst i
    | fupSegment root pass segment =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fup_family_cover T c hc reg hedge entry
          root pass hst i
    | fupHead root pass =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fup_family_cover T c hc reg hedge entry
          root pass hst i
    | fanStation root column =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fan_family_cover T c hc reg hedge entry
          root hst i
    | fanReset root live =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fan_family_cover T c hc reg hedge entry
          root hst i
    | fanHead root live =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fan_family_cover T c hc reg hedge entry
          root hst i
    | fanGate root live bay =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fan_family_cover T c hc reg hedge entry
          root hst i
  | outgoing after =>
    rw [hs] at hstage
    have h : (Stage.outgoing after.source.context after.frame : Stage code) = target :=
      Option.some.inj hstage
    subst h
    exact Tile.Construction.Passes.Out.OutgoingEntryCover.outgoing_entry_cover T c hc reg hedge
        after hs entry i

end Tile.Construction.Return.EntryRecipeCover



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Return in
open Tile.Construction.Return.EntryRecipeCover in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Cbp.MaterialStep in
theorem solution :
    ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1),
    Tile.Construction.Passes.Cbp.MaterialStep.EntryRecipeCover code
        hcode hseed :=
  @Tile.Construction.Return.EntryRecipeCover.entryRecipeCover_proof
end
