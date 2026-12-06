-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.PaintLiftPass.copyLU_zm
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:33:31.42197+00:00
-- url     : https://prove2.me/submissions/62344c63-79cc-47b6-ae43-5450036778ab

import Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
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
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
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
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Range
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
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

/-- The bounded substring check excludes every valid UTF-8 match position. -/
theorem noMatchRange_sound (s pattern : String) (hp : pattern ≠ "") (lo hi : Nat)
    (check : NoMatchRange s pattern lo hi) (p : s.toSlice.Pos)
    (hlo : lo ≤ p.offset.byteIdx) (hhi : p.offset.byteIdx < hi) :
    ¬ MatchesAt pattern p := by
  intro hm
  obtain ⟨q, hq⟩ := matchesAt_iff_exists_isLongestMatchAt.mp hm
  have hoff := ForwardStringSearcher.offset_of_isLongestMatchAt hp hq
  have heq := (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mp hq
  have hbound : p.offset.byteIdx < s.utf8ByteSize + 1 := by
    have h := p.le_endPos
    simp only [Slice.Pos.le_iff, Pos.Raw.le_iff, Slice.offset_endPos,
      Slice.byteIdx_rawEndPos, String.utf8ByteSize_toSlice] at h
    omega
  apply check ⟨p.offset.byteIdx, hbound⟩ hlo hhi
  simpa [hoff] using heq

/-- Replacing an absent nonempty pattern leaves a nonempty literal unchanged. -/
theorem replace_of_noMatch (s pattern replacement : String) (hp : pattern ≠ "")
    (hs : 0 < s.utf8ByteSize) (check : NoMatchRange s pattern 0 s.utf8ByteSize) :
    s.replace pattern replacement = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs
  have valid : IsValidSearchFrom pattern s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro p _ hhi
      apply noMatchRange_sound s pattern hp 0 s.utf8ByteSize check p (Nat.zero_le _)
      simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hhi
    · exact .endPos
  rw [replace_of_certificate s pattern replacement hp _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

theorem replace_of_oneMatch_raw (s pattern replacement beforeText afterText : String)
    (hp : pattern ≠ "") (cert : OneMatchCert s pattern beforeText afterText) :
    s.replace pattern replacement = beforeText ++ replacement ++ afterText := by
  obtain ⟨p, q, hpre, hpost, before, after, matchBytes, prefix_eq, suffix_eq⟩ := cert
  have valid : IsValidSearchFrom pattern s.toSlice.startPos
      [.rejected s.toSlice.startPos p, .matched p q, .rejected q s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · intro x _ hhi
      apply noMatchRange_sound s pattern hp 0 p.offset.byteIdx before x (Nat.zero_le _)
      exact hhi
    · apply IsValidSearchFrom.matched
      · apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
        simpa using matchBytes
      · apply IsValidSearchFrom.mismatched hpost
        · intro x hlo hhi
          apply noMatchRange_sound s pattern hp q.offset.byteIdx s.utf8ByteSize after x hlo
          simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hhi
        · exact .endPos
  rw [replace_of_certificate s pattern replacement hp _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [prefix_eq, suffix_eq, String.append_assoc]

/-- One source substitution, stated only through its semantic certificate. -/
theorem replace_of_oneMatch (s pattern replacement beforeText afterText : String)
    (hp : pattern ≠ "") (cert : OneMatchCert s pattern beforeText afterText) :
    s.replace pattern replacement = beforeText ++ replacement ++ afterText :=
  replace_of_oneMatch_raw s pattern replacement beforeText afterText hp cert

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

@[simp] theorem pos_apply0 (x y z : ℤ) : pos x y z 0 = x := rfl

@[simp] theorem pos_apply1 (x y z : ℤ) : pos x y z 1 = y := rfl

@[simp] theorem pos_apply2 (x y z : ℤ) : pos x y z 2 = z := rfl

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

theorem lu_spell (p : Parity) :
    northPortSpell (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3) = luText p := by
  cases p <;> decide

theorem lu_replace1 (p : Parity) :
    (luText p).replace "LFT1.END.LFT1D" "LFT.2" = luCopied p := by
  let s := luText p
  let a : s.toSlice.Pos := s.toSlice.pos ⟨34⟩ (by cases p <;> decide)
  let c : s.toSlice.Pos := s.toSlice.pos ⟨48⟩ (by cases p <;> decide)
  have cert : OneMatchCert s "LFT1.END.LFT1D" (luHead p) ",3]]]" :=
    ⟨a, c, by cases p <;> decide, by cases p <;> decide,
      by cases p <;> decide +kernel,
      by cases p <;> decide +kernel,
      by cases p <;> decide +kernel,
      by cases p <;> decide +kernel,
      by cases p <;> decide +kernel⟩
  rw [replace_of_oneMatch s "LFT1.END.LFT1D" "LFT.2" (luHead p) ",3]]]" (by decide) cert]
  cases p <;> decide +kernel

theorem lu_replace2 (p : Parity) :
    (luCopied p).replace "LFT1D" "LFT2" = luCopied p := by
  apply replace_of_noMatch _ _ _ (by decide)
  · cases p <;> decide
  · cases p <;> decide +kernel

/-- The LIFT_2 copy pass's first LU label (parity `p`, mode `mu`). -/
theorem copy_lu_spell (p : Parity) (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
    Tile.Construction.Passes.Lift.CopyFamily.copySpell 0 mu
        (northPortSpell (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3)) =
      luCopied p ++ "~" ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu := by
  rw [lu_spell]
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,
    Tile.Construction.Passes.Lift.CopyFamily.modeSpell,
        Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell,
    Tile.Construction.Passes.Lift.CopyFamily.passName,
        Tile.Construction.Passes.Lift.CopyFamily.passKey,
    Tile.Construction.Passes.Lift.CopyFamily.passNumber]
  rw [show (toString ((0 : Fin 2).val + 2)) = "2" from rfl]
  rw [show ("LFT." ++ "2" : String) = "LFT.2" from rfl,
    show ("LFT" ++ "2" : String) = "LFT2" from rfl, lu_replace1, lu_replace2]

/-- **The spelled LIFT_1 → LIFT_2 seam**: the launch `nextLaunch p k` that
ends LIFT_1's keyed route is the `zm` face of the first LU of the LIFT_2 copy
stations (driver `liftDriver (relabel (spellG2 0 mu)) p.flip v`, state
`identityState`, `mu = (k = T)`). -/
theorem lift1_launch_eq_lift2_lu (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (v : Position 3) (b : Bool) :
    ((liftDriver (relabel (spellG2 0 (decide (k = .T)))) p.flip v).first
        Tile.Construction.Passes.Lift.CopyFamily.identityState b).2 zm =
      some (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  simp only [liftDriver, translateMove, relabel, readerTileL, if_true, Option.map_some]
  change some (spellG2 0 (decide (k = .T)) (.rdr p.flip _ (.lo false 3))) = _
  simp only [spellG2, spellG, Bool.false_eq_true, if_false]
  rw [copy_lu_spell]
  cases p <;> cases k <;> decide

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.PaintLiftPass
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftPass

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass stationRun finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN nextLaunch)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG spellG2 tag readerTileL liftDriver)

open Tile.Construction.Passes.Lift.Lift1RouteJ (spellR luTileR eT headE mvS sh32)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation

open Tile.Construction.Passes.Lift.PaintLiftRoute

noncomputable section

/-- The copy LU receives the LIFT_1 route's launch on `-z`. -/
theorem copyLU_zm_proof (p : Parity) (k : RouteKey) :
    copyLU p.flip 0 (decide (k = .T)) zm = some (nextLaunch p k) := by
  have h := Tile.Construction.Passes.Lift.Lift1J.lift1_launch_eq_lift2_lu p k 0 false
  simp only [liftDriver] at h
  exact h

end

end Tile.Construction.Passes.Lift.PaintLiftPass



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.PaintLiftPass in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control (State step initial) in
open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass stationRun finalRouteKey) in
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN nextLaunch) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Out.BtermLiftJ (P) in
open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG spellG2 tag readerTileL liftDriver) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (spellR luTileR eT headE mvS sh32) in
open Tile.Construction.Passes.Lift.PaintChain in
open Tile.Construction.Passes.Lift.PaintLiftStation in
open Tile.Construction.Passes.Lift.PaintLiftRoute in
theorem solution :
    ∀ (p : Parity) (k : RouteKey),
    copyLU p.flip 0 (decide (k = .T)) zm = some (nextLaunch p k) :=
  @Tile.Construction.Passes.Lift.PaintLiftPass.copyLU_zm_proof
end
