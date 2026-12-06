-- Prove2me | solution 1 for Tile.Construction.Passes.Fup.TemplateTables.seg_route0
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:23:07.06773+00:00
-- url     : https://prove2.me/submissions/304ae377-4096-43fc-9268-463410ccba7f

import Definitions.hex_1c.hex_a0.Def_Tile_Construction_Passes_Fup_TemplateTables
import Definitions.hex_7b.hex_ee.Def_Tile_Construction_Passes_Fup_RouteShiftBase
import Definitions.hex_aa.hex_c6.Def_Tile_Construction_Passes_Fup_StepG
import Theorems.hex_5a.hex_a4.Thm_Tile_Construction_Passes_Fup_G4Codec_enc0_spec
import Definitions.hex_29.hex_08.Def_Tile_Construction_Passes_Fup_StockCodes_grp
import Theorems.hex_8e.hex_49.Thm_Tile_Construction_Passes_Lift_Lift1J_allShapes
import Definitions.hex_62.hex_c8.Def_Tile_Construction_Passes_Fup_G4Contact
import Theorems.hex_f7.hex_95.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_faces_all
import Definitions.hex_aa.hex_e6.Def_Tile_Construction_Passes_Fup_TypedRows
import Theorems.hex_20.hex_ec.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_nodup_all
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Basic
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
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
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
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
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

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.RowBuckets
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

theorem codeBucketFrom_nil (c k : Nat) : codeBucketFrom c k [] = [] := rfl

theorem codeBucketFrom_cons (c k a : Nat) (as : List Nat) :
    codeBucketFrom c k (a :: as) =
      if a = c then k :: codeBucketFrom c (k + 1) as else codeBucketFrom c (k + 1) as := rfl

/-- Membership in a bucket: position `i` holds `c`. -/
theorem mem_codeBucketFrom (c : Nat) : ∀ (l : List Nat) (k i : Nat),
    i ∈ codeBucketFrom c k l ↔ k ≤ i ∧ l[i - k]? = some c
  | [], k, i => by
    rw [codeBucketFrom_nil]
    constructor
    · intro h
      simp at h
    · rintro ⟨_, h⟩
      simp at h
  | a :: as, k, i => by
    have ih := mem_codeBucketFrom c as (k + 1) i
    have key : (k ≤ i ∧ (a :: as)[i - k]? = some c) ↔
        ((i = k ∧ a = c) ∨ (k + 1 ≤ i ∧ as[i - (k + 1)]? = some c)) := by
      constructor
      · rintro ⟨hki, h⟩
        rcases Nat.lt_or_ge k i with hlt | hge
        · right
          refine ⟨hlt, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ] at h
          exact h
        · left
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero] at h
          exact ⟨by omega, Option.some.inj h⟩
      · rintro (⟨hik, hac⟩ | ⟨hlt, h⟩)
        · refine ⟨by omega, ?_⟩
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero, hac]
        · refine ⟨by omega, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ]
          exact h
    rw [key, codeBucketFrom_cons]
    by_cases hac : a = c
    · rw [if_pos hac, List.mem_cons, ih]
      constructor
      · rintro (hik | h)
        · exact Or.inl ⟨hik, hac⟩
        · exact Or.inr h
      · rintro (⟨hik, _⟩ | h)
        · exact Or.inl hik
        · exact Or.inr h
    · rw [if_neg hac, ih]
      constructor
      · intro h
        exact Or.inr h
      · rintro (⟨_, h⟩ | h)
        · exact absurd h hac
        · exact h

theorem indexBucket_bucketsOf (codes : Array Nat) {n c : Nat} (hc : c < n) :
    indexBucket (bucketsOf codes n) c = (codeBucketFrom c 0 codes.toList).toArray := by
  unfold indexBucket bucketsOf
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hc]
  rfl

theorem indexBucket_bucketsOf_of_le (codes : Array Nat) {n c : Nat} (hc : n ≤ c) :
    indexBucket (bucketsOf codes n) c = #[] := by
  unfold indexBucket bucketsOf
  have hlen : ((List.range n).map fun c => (codeBucketFrom c 0 codes.toList).toArray).length ≤
      c := by
    rw [List.length_map, List.length_range]
    exact hc
  rw [List.getElem?_toArray, List.getElem?_eq_none hlen]
  rfl

/-- **Membership in a computed bucket.** -/
theorem mem_bucketsOf (codes : Array Nat) (n c i : Nat) :
    i ∈ indexBucket (bucketsOf codes n) c ↔ c < n ∧ codes[i]? = some c := by
  rcases Nat.lt_or_ge c n with hc | hc
  · have hm : i ∈ (codeBucketFrom c 0 codes.toList).toArray ↔
        i ∈ codeBucketFrom c 0 codes.toList := by simp
    rw [indexBucket_bucketsOf codes hc, hm, mem_codeBucketFrom, Nat.sub_zero,
      Array.getElem?_toList]
    constructor
    · intro h
      exact ⟨hc, h.2⟩
    · intro h
      exact ⟨Nat.zero_le i, h.2⟩
  · rw [indexBucket_bucketsOf_of_le codes hc]
    constructor
    · intro h
      simp at h
    · rintro ⟨h, _⟩
      omega

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A bucket lists its positions in increasing order. -/
theorem codeBucketFrom_sorted (c : Nat) : ∀ (l : List Nat) (k : Nat),
    (codeBucketFrom c k l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: as, k => by
      rw [codeBucketFrom_cons]
      have ih := codeBucketFrom_sorted c as (k + 1)
      split
      · exact List.Pairwise.cons
          (fun j hj => by have := ((mem_codeBucketFrom c as (k + 1) j).mp hj).1; omega) ih
      · exact ih

/-- **Every bucket is strictly increasing.** -/
theorem indexBucket_bucketsOf_sorted (codes : Array Nat) (n c : Nat) :
    (indexBucket (bucketsOf codes n) c).toList.Pairwise (· < ·) := by
  by_cases hc : c < n
  · rw [indexBucket_bucketsOf codes hc]
    exact codeBucketFrom_sorted c codes.toList 0
  · rw [indexBucket_bucketsOf_of_le codes (by omega)]
    exact List.Pairwise.nil

end Tile.Checker.FiniteSingletonTrace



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

-- source: Tile.Construction.Passes.Lift.CopyFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Shear

@[simp] theorem identity_written (b : Bool) :
    written identityState b = b := by cases b <;> decide

end Tile.Construction.Passes.Lift.CopyFamily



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

theorem tag'_priv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = true) : tag' p s b q l = .prv p s b l := by
  cases l <;> simp_all [isPriv, tag']

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem tag'_cur (p : Parity) (s : State) (b b' : Bool) (q q' : State) (l : LL)
    (h : isCur l = true) : tag' p s b q l = tag' p s b' q' l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, tag']
  | _ => simp_all [isCur, tag']

theorem tag'_nxt (p : Parity) (s s' : State) (b b' : Bool) (q : State) (l : LL)
    (h : isNxt l = true) : tag' p s b q l = tag' p s' b' q l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, tag']
  | _ => simp_all [isNxt, tag']

/-- Current-state labels are tagged independently of the bit and the successor. -/
theorem relabel_tag'_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (p : Parity)
    (s : State) (b b' : Bool) (q q' : State) :
    relabel (tag' p s b q) t = relabel (tag' p s b' q') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_cur p s b b' q q' l hl)

/-- Next-state labels are tagged independently of the current state and bit. -/
theorem relabel_tag'_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (p : Parity)
    (s s' : State) (b b' : Bool) (q : State) :
    relabel (tag' p s b q) t = relabel (tag' p s' b' q) t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_nxt p s s' b b' q l hl)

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

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ ents p b w, inOK p b en = true ∧ ∀ e, FaceF (ents p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

/-- **The receiving face of every station entry.**  In the context
`(p, s, b)`, the global label an entry receives has that entry (tagged) as
its unique receiver, on the entry's receiving face.  By cases on the label:
private labels by the search (distinct private labels); state-scoped labels
by their formula tile, whose tags agree because current-state tiles carry only
current-state labels and next-state tiles only next-state labels. -/
theorem recv_in (p : Parity) (s : State) (b : Bool) (hF : ShapeFacts p b (written s b))
    (en : Ent) (hen : en ∈ ents p b (written s b)) :
    recvTile (tag p s b (inLab en)) = some (relabel (tag p s b) en.t) ∧
      dirG (tag p s b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag, tag'_priv _ _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp [tag]
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        have hnx : nxt = false := by simpa using hcond
        subst hnx
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', Bool.false_eq_true, if_false, recvTile, recvF, tagFor, if_true,
          Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag'_cur (readerTile_cur false .lu) _ _ _ _ _ _
      · have hnx : nxt = true := by simpa [hn] using hcond
        subst hnx
        simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', if_true, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag'_nxt (loTile_nxt p n en.t hr) p (step s b) s false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag'_cur hc p s false b (step s false) (step s b)]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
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
      rw [relabel_tag'_nxt hn p (step s b) s false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

theorem dirG_tag_nonpriv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = false) : dirG (tag' p s b q l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag', dirG, dirF]
  | _ => simp_all [isPriv, tag', dirG]

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Route (point prior)

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

end Mirror

section Shear

variable (base : LR → String)

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

theorem inFaceR (en : EntR) (h : (en.t en.ind).isSome = true) :
    en.t en.ind = some (inLabR en) := by
  unfold inLabR
  cases ht : en.t en.ind with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l => rfl

theorem find_allE {L : List EntR} (hnd : (L.map inLabR).Nodup) {en : EntR} (hen : en ∈ L) :
    L.find? (fun x => inLabR x == inLabR en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLabR x = inLabR en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_contra hxe
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg some h.symm) hxe
        · exact h
      exact (List.nodup_cons.mp hnd).1 (hx ▸ List.mem_map_of_mem hen')
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLabR h.symm) hx
        · exact h
      exact ih (List.nodup_cons.mp hnd).2 hen'

/-- **The receiving face of every route entry**: the tagged label it receives
has that tagged entry as its unique receiver, on its receiving face. -/
theorem recvR_in (p : Parity) (k : RouteKey) (en : EntR) (hen : en ∈ allE) :
    recvR (tagR p k (inLabR en)) = some (relabel (tagR p k) en.t) ∧
      dirR (tagR p k (inLabR en)) = en.ind := by
  simp only [tagR, recvR, dirR, searchR, find_allE nodup_all hen]
  exact ⟨rfl, rfl⟩

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Fup.IdentityTiles
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityTiles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lft1Control (step written)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag' relabel stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL idS)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles)

theorem rtL_eq (p : Parity) : rtL p = routeLab p := by
  funext l
  change (if l = .resetStart then Sum.inl (tag' p idS false (step idS false) .reset)
      else Sum.inr (tagR p .D l)) =
    (if l = .resetStart then Sum.inl (tag' p idS false idS .reset) else Sum.inr (tagR p .D l))
  rw [step_idS]

theorem routeTiles_eq (p : Parity) : routeTiles p = idRouteTiles p := by
  unfold routeTiles idRouteTiles
  rw [rtL_eq]

end Tile.Construction.Passes.Fup.IdentityTiles



end

-- source: Tile.Construction.Passes.Fup.TypedTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 templatesP stationTiles routeTiles tileBitDep faces)

theorem rowOf_lt (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    rowOf t < templates0.length :=
  List.findIdx_lt_length_of_exists ⟨faces t, h, decide_eq_true rfl⟩

/-- **The link**: a tile of the pass sits at its row. -/
theorem rowOf_link (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    templates0[rowOf t]? = some (faces t) := by
  have hl := rowOf_lt t h
  unfold rowOf at hl ⊢
  rw [List.getElem?_eq_getElem hl]
  exact congrArg some (of_decide_eq_true (List.findIdx_getElem (w := hl)))

theorem mem_templatesP_route (p : Parity) (m : MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : faces (relabel (rtL p) m.2) ∈
        templatesP p := by
  unfold templatesP routeTiles
  exact List.mem_map_of_mem (List.mem_append_right _
    (List.mem_map_of_mem (f := fun m => relabel (rtL p) m.2) hm))

theorem mem_templates0_of {p : Parity} {r : List (Option FLab)} (h : r ∈ templatesP p) : r ∈
    templates0 := by
  unfold templates0
  cases p
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

theorem route_mem (p : Parity) (m : MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : faces (relabel (rtL p) m.2) ∈ templates0 :=
  mem_templates0_of (mem_templatesP_route p m hm)

end Tile.Construction.Passes.Fup.TypedTables



end

-- source: Tile.Construction.Passes.Fup.G4Codec
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP)

/-- A non-launch label in pass `j` is `pass j` of it. -/
theorem passLab_of (j : Fin 9) (x : FLab) (hl : isLaunch x = false) : passLab j x = .pass j x := by
  rcases x with g | ⟨p, k, l⟩
  · rfl
  · cases l <;> first | rfl | (cases hl)

end Tile.Construction.Passes.Fup.G4Codec



end

-- source: Tile.Construction.Passes.Fup.G4Rows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch passLab_of parityBit enc0_spec)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Length (templates0_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem getD_eq' {α : Type} (L : List α) (s : ℕ) (d : α) : L.getD s d = (L[s]?).getD d := by
  rw [List.getD_eq_getElem?_getD]

theorem getD_of_lt {α : Type} (L : List α) (d : α) (s : ℕ) (h : s < L.length) : L.getD s d =
    L[s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_map_opt {α β : Type} (f : α → β) (L : List (Option α)) (i : ℕ) :
    (L.map (Option.map f)).getD i none = (L.getD i none).map f := by
  rw [getD_eq', getD_eq', List.getElem?_map]
  cases L[i]? with
  | none => rfl
  | some a => rfl

theorem mem_of_getD_some {α : Type} (L : List (Option α)) (i : ℕ) (x : α)
    (h : L.getD i none = some x) :
    some x ∈ L := by
  rw [getD_eq'] at h
  cases hL : L[i]? with
  | none =>
    rw [hL] at h
    simp at h
  | some y =>
    rw [hL, Option.getD_some] at h
    rw [← h]
    exact List.mem_of_getElem? hL

/-- Entry `n i + r` of a `flatMap` of lists of length `n` is entry `r` of block `i`. -/
theorem getElem?_flatMap_const {α β : Type} (n : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = n) :
    ∀ (L : List α) (i r : ℕ), r < n → (L.flatMap f)[n * i + r]? = L[i]?.bind fun a => (f a)[r]?
  | [], _, _, _ => by simp
  | a :: L, 0, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_left (by
          rw [hf, Nat.mul_zero, Nat.zero_add]; exact hr)]
      simp
  | a :: L, i + 1, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.left_distrib]; omega), hf,
        show n * (i + 1) + r - n = n * i + r by rw [Nat.left_distrib]; omega,
        getElem?_flatMap_const n f hf L i r hr]
      simp

theorem finRange9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide +kernel

theorem finRange9_get : ∀ (j : ℕ) (hj : j < 9), (List.finRange 9)[j]? = some ⟨j, hj⟩
  | 0, _ => by rw [finRange9]; rfl
  | 1, _ => by rw [finRange9]; rfl
  | 2, _ => by rw [finRange9]; rfl
  | 3, _ => by rw [finRange9]; rfl
  | 4, _ => by rw [finRange9]; rfl
  | 5, _ => by rw [finRange9]; rfl
  | 6, _ => by rw [finRange9]; rfl
  | 7, _ => by rw [finRange9]; rfl
  | 8, _ => by rw [finRange9]; rfl
  | _ + 9, h => absurd h (by omega)

/-- **The fields of an encoded row are its face codes.** -/
theorem tileRowsG_get? (s : ℕ) (h : s < 7886) :
    tileRowsG[s]? = some ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4, codeG s 5⟩ := by
  have h' : s < stockRowsT.length := by rw [stockRowsT_length]; exact h
  unfold tileRowsG
  rw [List.getElem?_map, List.getElem?_eq_getElem h', ← getD_of_lt stockRowsT [] s h'] <;> rfl

/-- Row `876 j + r` of the FUP rows is template `r` in pass `j`. -/
theorem fupRows_get (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    fupRows[876 * j + r]? = (templates0[r]?).map fun t => t.map (Option.map (passLab ⟨j, hj⟩)) := by
  rw [fupRows_eq, getElem?_flatMap_const 876 passBlock passBlock_length (List.finRange 9) j r hr,
    finRange9_get j hj, Option.bind_some]
  unfold passBlock
  rw [List.getElem?_map]

theorem stockRowsT_pass (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    stockRowsT.getD (876 * j + r) [] = (templates0.getD r []).map
        (Option.map (passLab ⟨j, hj⟩)) := by
  have hlt : 876 * j + r < fupRows.length := by rw [fupRows_length]; omega
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  rw [getD_eq' stockRowsT, getD_eq' templates0, stockRowsT_def, List.getElem?_append_left hlt,
    fupRows_get j hj r hr, List.getElem?_eq_getElem hr'] <;> rfl

theorem stockRowsT_fan (k : ℕ) :
    stockRowsT.getD (7884 + k) [] = [fanRowT .even, fanRowT .odd].getD k [] := by
  have hle : fupRows.length ≤ 7884 + k := by rw [fupRows_length]; omega
  rw [getD_eq' stockRowsT, getD_eq' [fanRowT .even, fanRowT .odd], stockRowsT_def,
    List.getElem?_append_right hle, fupRows_length, Nat.add_sub_cancel_left]

theorem stockRowsT_out (s : ℕ) (hs : 7886 ≤ s) : stockRowsT.getD s [] = [] :=
  List.getD_eq_default _ _ (by rw [stockRowsT_length]; exact hs)

/-- **The labels of a pass row**: pass `j` of the template's labels. -/
theorem labG_pass (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) :
    labG (876 * j + r) i = (tlab r i).map (passLab ⟨j, hj⟩) := by
  unfold labG faceAt tlab
  rw [stockRowsT_pass j hj r hr, getD_map_opt]

theorem tlab_occ (r i : ℕ) (hr : r < 876) (x : FLab) (h : tlab r i = some x) :
    OccF x templates0 := by
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  show ∃ row ∈ templates0, some x ∈ row
  refine ⟨templates0.getD r [], ?_, mem_of_getD_some _ i x h⟩
  rw [getD_of_lt templates0 [] r hr']
  exact List.getElem_mem hr'

theorem nextLab_lt (j : ℕ) (hj : j < 8) (p : Parity) :
    nextLab ⟨j, by omega⟩ p = .pass ⟨j + 1, by omega⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (show j + 1 < 9 by omega) h

theorem nextLab_zero (p : Parity) : nextLab 0 p = .pass ⟨1, by decide⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (by decide) h

theorem nextLab_last (p : Parity) : nextLab ⟨8, by decide⟩ p = .fan p.flip := by
  unfold nextLab
  split
  · rename_i h
    exact absurd h (by decide)
  · rfl

theorem enc0_lu_lt (q : Parity) : enc0 (luLab q) < 876 := by
  cases q <;> decide +kernel

theorem K_nonlaunch (x : FLab) (hl : isLaunch x = false) : enc (passLab 0 x) = enc0 x := by
  rw [passLab_of 0 x hl]
  show 876 * (0 : Fin 9).val + enc0 x = enc0 x
  have h0 : ((0 : Fin 9) : ℕ) = 0 := rfl
  omega

theorem K_launch (p : Parity) (k : RouteKey) :
    enc (passLab 0 (.inr (p, k, .launch))) = 876 + enc0 (luLab p.flip) := by
  show enc (nextLab 0 p) = 876 + enc0 (luLab p.flip)
  rw [nextLab_zero]
  show 876 * 1 + enc0 (luLab p.flip) = 876 + enc0 (luLab p.flip)
  omega

/-- **The pass-`0` code of a face**: blank, a non-launch label (`enc0 x + 1 ≤ 876`), or a launch,
which carries pass `1`'s LU code (`877 + enc0 (luLab p.flip)`). -/
theorem c0_cases (r i : ℕ) (hr : r < 876) :
    (tlab r i = none ∧ c0 r i = 0) ∨
    (∃ x, tlab r i = some x ∧ isLaunch x = false ∧ c0 r i = enc0 x + 1 ∧ enc0 x < 876) ∨
    (∃ (p : Parity) (k : RouteKey), tlab r i = some (.inr (p, k, .launch)) ∧
      c0 r i = 877 + enc0 (luLab p.flip)) := by
  cases ht : tlab r i with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    unfold c0
    rw [ht] <;> rfl
  | some x =>
    right
    cases hl : isLaunch x with
    | false =>
      left
      have hs := enc0_spec x (tlab_occ r i hr x ht) hl
      refine ⟨x, rfl, hl, ?_, hs.1⟩
      unfold c0
      rw [ht]
      show enc (passLab 0 x) + 1 = enc0 x + 1
      rw [K_nonlaunch x hl]
    | true =>
      right
      rcases x with g | ⟨p, k, l⟩
      · cases hl
      · cases l
        all_goals try (cases hl; done)
        refine ⟨p, k, rfl, ?_⟩
        unfold c0
        rw [ht]
        show enc (passLab 0 (.inr (p, k, .launch))) + 1 = 877 + enc0 (luLab p.flip)
        rw [K_launch p k]
        omega

theorem c0_le (r i : ℕ) (hr : r < 876) : c0 r i ≤ 1752 := by
  rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, -, h⟩
  · omega
  · omega
  · have := enc0_lu_lt p.flip
    omega

/-- **A pass row carries the pass-`0` code shifted by `876` per pass** (except a launch face in the
last pass). -/
theorem codeG_shift (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) (h : j < 8 ∨ c0 r i ≤ 876) :
    codeG (876 * j + r) i = if c0 r i = 0 then 0 else c0 r i + 876 * j := by
  have hL : codeG (876 * j + r) i = portCode ((tlab r i).map (passLab ⟨j, hj⟩)) := by
    unfold codeG
    rw [labG_pass j hj r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨ht, h0⟩ | ⟨x, ht, hl, h0, -⟩ | ⟨p, k, ht, h0⟩
  · rw [ht, if_pos h0] <;> rfl
  · have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (passLab ⟨j, hj⟩ x) + 1 = enc0 x + 1 + 876 * j
    rw [passLab_of ⟨j, hj⟩ x hl]
    show 876 * j + enc0 x + 1 = enc0 x + 1 + 876 * j
    omega
  · have hj8 : j < 8 := by omega
    have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (nextLab ⟨j, hj⟩ p) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    rw [nextLab_lt j hj8 p]
    show 876 * (j + 1) + enc0 (luLab p.flip) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    omega

/-- Pass `0` reads its own codes. -/
theorem codeG_base (r i : ℕ) (hr : r < 876) : codeG r i = c0 r i := by
  have h := codeG_shift 0 (by decide) r i hr (Or.inl (by decide))
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h]
  split_ifs with h0 <;> omega

/-- A launch face in the last pass carries FAN's launch code. -/
theorem codeG_last_launch (r i : ℕ) (hr : r < 876) (hl : 877 ≤ c0 r i) :
    7885 ≤ codeG (876 * 8 + r) i ∧ codeG (876 * 8 + r) i ≤ 7886 := by
  have hL : codeG (876 * 8 + r) i = portCode ((tlab r i).map (passLab ⟨8, by decide⟩)) := by
    unfold codeG
    rw [labG_pass 8 (by omega) r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨-, h0⟩ | ⟨x, -, -, h0, hlt⟩ | ⟨p, k, ht, -⟩
  · omega
  · omega
  · rw [ht]
    show 7885 ≤ enc (nextLab ⟨8, by decide⟩ p) + 1 ∧ enc (nextLab ⟨8, by decide⟩ p) + 1 ≤ 7886
    rw [nextLab_last p]
    cases p <;> decide

/-- FAN's launch rows carry blank faces and FAN codes only. -/
theorem fanRow_code (p : Parity) : ∀ i : ℕ,
    portCode ((fanRowT p).getD i none) = 0 ∨
      (7885 ≤ portCode ((fanRowT p).getD i none) ∧ portCode ((fanRowT p).getD i none) ≤ 7888)
  | 0 => by cases p <;> decide
  | 1 => by cases p <;> decide
  | 2 => by cases p <;> decide
  | 3 => by cases p <;> decide
  | 4 => by cases p <;> decide
  | 5 => by cases p <;> decide
  | i + 6 => by
      rw [List.getD_eq_default _ _ (show (fanRowT p).length ≤ i + 6 by show 6 ≤ i + 6; omega)]
      left
      rfl

theorem codeG_fan (k i : ℕ) (hk : k < 2) :
    codeG (7884 + k) i = 0 ∨ (7885 ≤ codeG (7884 + k) i ∧ codeG (7884 + k) i ≤ 7888) := by
  unfold codeG labG faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact fanRow_code .even i
  · exact fanRow_code .odd i

/-- **A stock row's code, from its pass and template.** -/
theorem codeG_decomp (s e : ℕ) (hs : s < 7884) :
    (c0 (s % 876) e = 0 ∧ codeG s e = 0) ∨
    (c0 (s % 876) e ≠ 0 ∧ (s / 876 < 8 ∨ c0 (s % 876) e ≤ 876) ∧
      codeG s e = c0 (s % 876) e + 876 * (s / 876)) ∨
    (s / 876 = 8 ∧ 877 ≤ c0 (s % 876) e ∧ 7885 ≤ codeG s e ∧ codeG s e ≤ 7886) := by
  have hr : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hj : s / 876 < 9 := by omega
  have hdm : 876 * (s / 876) + s % 876 = s := Nat.div_add_mod s 876
  by_cases hc : s / 876 < 8 ∨ c0 (s % 876) e ≤ 876
  · have h := codeG_shift (s / 876) hj (s % 876) e hr hc
    rw [hdm] at h
    by_cases h0 : c0 (s % 876) e = 0
    · left
      exact ⟨h0, by rw [h, if_pos h0]⟩
    · right
      left
      exact ⟨h0, hc, by rw [h, if_neg h0]⟩
  · right
    right
    have h8 : s / 876 = 8 := by omega
    have hl : 877 ≤ c0 (s % 876) e := by omega
    have h := codeG_last_launch (s % 876) e hr hl
    rw [show 876 * 8 + s % 876 = s by omega] at h
    exact ⟨h8, hl, h.1, h.2⟩

/-- Every face code is below `7889` (the codes `0 … 7888` of `Label = Fin 7888` plus blank). -/
theorem codeG_lt (s i : ℕ) : codeG s i < 7889 := by
  by_cases hs : s < 7884
  · rcases codeG_decomp s i hs with ⟨-, h⟩ | ⟨-, hc, h⟩ | ⟨-, -, -, h⟩
    · omega
    · have := c0_le (s % 876) i (Nat.mod_lt _ (by decide))
      omega
    · omega
  · by_cases hs' : s < 7886
    · have h := codeG_fan (s - 7884) i (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · have h0 : ([] : List (Option FupLab)).getD i none = none :=
        List.getD_eq_default _ _ (by simp)
      unfold codeG labG faceAt
      rw [stockRowsT_out s (by omega), h0]
      show 0 < 7889
      decide

theorem mem_bucketG (e u s : ℕ) : s ∈ bucketG e u ↔ s < 7886 ∧ codeG s e = u := by
  simp [bucketG]

theorem bucketG_sorted (e u : ℕ) : (bucketG e u).Pairwise (· < ·) := by
  unfold bucketG
  exact (List.pairwise_lt_range (n := _)).filter _

end Tile.Construction.Passes.Fup.G4Rows



end

-- source: Tile.Construction.Passes.Fup.G4Faces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Faces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even stationL_length_odd stationBitDep_length_even stationBitDep_length_odd routeTiles_length)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_shift codeG_base bucketG getD_of_lt tlab_occ enc0_lu_lt)

theorem templates0_eq : templates0 = allT.map faces := by
  unfold allT
  rw [List.map_append] <;> rfl

theorem len_s0e : (stationTiles .even false).length = 142 := by
  rw [stationTiles_length, stationL_length_even]

theorem len_s0o : (stationTiles .odd false).length = 146 := by
  rw [stationTiles_length, stationL_length_odd]

theorem tilesP_length_even : (tilesP .even).length = 433 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0e, stationBitDep_length_even, routeTiles_length]
    <;> omega

theorem tilesP_length_odd : (tilesP .odd).length = 443 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0o, stationBitDep_length_odd, routeTiles_length]
    <;> omega

theorem allT_length : allT.length = 876 := by
  unfold allT
  rw [List.length_append, tilesP_length_even, tilesP_length_odd] <;> omega

theorem tlab_eq (r i : ℕ) (hr : r < allT.length) : tlab r i = (faces allT[r]).getD i none := by
  unfold tlab
  have h' : r < (allT.map faces).length := by rw [List.length_map]; exact hr
  rw [templates0_eq, getD_of_lt (allT.map faces) [] r h', List.getElem_map]

end Tile.Construction.Passes.Fup.G4Faces



end

-- source: Tile.Construction.Passes.Fup.StockBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Face codes are below `labelCount + 1`: the code range of the receiver buckets. -/
theorem faceCode_lt (port : GluePort Label) : faceCode port < labelCount + 1 := by
  cases port with
  | none => exact Nat.zero_lt_succ _
  | some label => exact Nat.succ_lt_succ label.isLt

theorem directionCodes_length (direction : Direction 3) :
    (directionCodes direction).length = stockCount := by
  unfold directionCodes
  rw [List.length_map, tileRows_length]

theorem directionCodes_get (direction : Direction 3) (i : Nat) (hi : i < stockCount) :
    (directionCodes direction)[i]? = some (faceCode (inventoryTileAt i direction)) := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  unfold directionCodes
  rw [List.getElem?_map, List.getElem?_eq_getElem hil]
  rfl

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.G4Anchor
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Anchor

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles tileBitDep faces passLab)

open Tile.Construction.Passes.Fup.IdentityTiles (idStationTiles idRouteTiles stationTiles_eq routeTiles_eq)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 codeG labG faceAt portCode tileRowsG tileRowsG_length tileRowsG_get? stockRowsT_fan codeG_shift codeG_last_launch)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT allT_length tlab_eq)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Fup.RestrictCodeCore (anchorCode)

theorem rk_le (i : ℕ) : rk i ≤ 5 := by
  unfold rk
  split_ifs <;> omega

theorem pairOK_spec {p : Parity} {A B : List (PhysicalTile 3 FLab)} (h : pairOK p A B = true) :
    (∀ t ∈ A ++ B, anchorOK p t = true) ∧ ((A ++ B).map keyT).Nodup := by
  unfold pairOK at h
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem idAn_e01 : pairOK .even (idStationTiles .even false)
    ((idStationTiles .even true).filter tileBitDep) = true := by
  decide +kernel

theorem idAn_e0R : pairOK .even (idStationTiles .even false) (idRouteTiles .even) = true := by
  decide +kernel

theorem idAn_e1R : pairOK .even ((idStationTiles .even true).filter tileBitDep)
    (idRouteTiles .even) = true := by
  decide +kernel

theorem idAn_o01 : pairOK .odd (idStationTiles .odd false)
    ((idStationTiles .odd true).filter tileBitDep) = true := by
  decide +kernel

theorem idAn_o0R : pairOK .odd (idStationTiles .odd false) (idRouteTiles .odd) = true := by
  decide +kernel

theorem idAn_o1R : pairOK .odd ((idStationTiles .odd true).filter tileBitDep)
    (idRouteTiles .odd) = true := by
  decide +kernel

theorem an_e01 : pairOK .even (stationTiles .even false)
    ((stationTiles .even true).filter tileBitDep) = true := by
  rw [stationTiles_eq, stationTiles_eq]
  exact idAn_e01

theorem an_e0R : pairOK .even (stationTiles .even false) (routeTiles .even) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_e0R

theorem an_e1R : pairOK .even ((stationTiles .even true).filter tileBitDep)
    (routeTiles .even) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_e1R

theorem an_o01 : pairOK .odd (stationTiles .odd false)
    ((stationTiles .odd true).filter tileBitDep) = true := by
  rw [stationTiles_eq, stationTiles_eq]
  exact idAn_o01

theorem an_o0R : pairOK .odd (stationTiles .odd false) (routeTiles .odd) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_o0R

theorem an_o1R : pairOK .odd ((stationTiles .odd true).filter tileBitDep)
    (routeTiles .odd) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_o1R

theorem pieces_anchorOK {p : Parity} {S0 S1 R : List (PhysicalTile 3 FLab)}
    (h01 : pairOK p S0 S1 = true)
    (h0R : pairOK p S0 R = true) : ∀ t ∈ (S0 ++ S1) ++ R, anchorOK p t = true := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact (pairOK_spec h01).1 t h
  · exact (pairOK_spec h0R).1 t (List.mem_append_right _ h)

theorem pieces_nodup {p : Parity} {S0 S1 R : List (PhysicalTile 3 FLab)}
    (h01 : pairOK p S0 S1 = true)
    (h0R : pairOK p S0 R = true) (h1R : pairOK p S1 R = true) :
        (((S0 ++ S1) ++ R).map keyT).Nodup := by
  have n01 := (pairOK_spec h01).2
  have n0R := (pairOK_spec h0R).2
  have n1R := (pairOK_spec h1R).2
  rw [List.map_append] at n0R n1R ⊢
  refine List.nodup_append.mpr ⟨n01, (List.nodup_append.mp n0R).2.1, ?_⟩
  intro a ha b hb
  rw [List.map_append, List.mem_append] at ha
  rcases ha with ha | ha
  · exact (List.nodup_append.mp n0R).2.2 a ha b hb
  · exact (List.nodup_append.mp n1R).2.2 a ha b hb

theorem even_anchorOK : ∀ t ∈ tilesP .even, anchorOK .even t = true := pieces_anchorOK an_e01 an_e0R

theorem odd_anchorOK : ∀ t ∈ tilesP .odd, anchorOK .odd t = true := pieces_anchorOK an_o01 an_o0R

theorem allT_nodup : (allT.map keyT).Nodup := by
  have he : ((tilesP .even).map keyT).Nodup := pieces_nodup an_e01 an_e0R an_e1R
  have ho : ((tilesP .odd).map keyT).Nodup := pieces_nodup an_o01 an_o0R an_o1R
  unfold allT
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨he, ho, ?_⟩
  intro a ha b hb hab
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hb
  have h1 := even_anchorOK t ht
  have h2 := odd_anchorOK t' ht'
  unfold anchorOK at h1 h2
  rw [decide_eq_true_eq] at h1 h2
  simp only [loA, hiA] at h1 h2
  have r1 := rk_le (afdC (codeT t))
  have r2 := rk_le (afdC (codeT t'))
  unfold keyT at hab
  omega

end Tile.Construction.Passes.Fup.G4Anchor



end

-- source: Tile.Construction.Passes.Fup.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem directionRows_eq (d : Direction 3) :
    directionRows d = bucketsOf (directionCodes d).toArray (labelCount + 1) := by
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- **The bucket law of the receiver index.**  A row is in the bucket of a code in one direction
exactly when its face in that direction carries the code. -/
theorem mem_directionRows (d : Direction 3) (code i : Nat) :
    i ∈ indexBucket (directionRows d) code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i d) = code := by
  rw [directionRows_eq, mem_bucketsOf, List.getElem?_toArray]
  constructor
  · rintro ⟨-, hi⟩
    have hlt : i < stockCount := by
      have h := (List.getElem?_eq_some_iff.mp hi).1
      rwa [directionCodes_length] at h
    refine ⟨hlt, ?_⟩
    rw [directionCodes_get d i hlt] at hi
    exact Option.some.inj hi
  · rintro ⟨hlt, rfl⟩
    exact ⟨faceCode_lt _, directionCodes_get d i hlt⟩

/-- Every receiver bucket is strictly increasing. -/
theorem directionRows_sorted (d : Direction 3) (code : Nat) :
    (indexBucket (directionRows d) code).toList.Pairwise (· < ·) := by
  rw [directionRows_eq]
  exact indexBucket_bucketsOf_sorted _ _ _

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.G4Contact
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Contact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag dirG Ent ents annotate parentC relabel inLab allShapes recv_in inFace_some dirG_tag_nonpriv stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR dirR EntR annotateR eT eLo eW eH allE luE inLabR recvR_in inFaceR faces_all sub_allE TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL dirFL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 stationTiles routeTiles tileBitDep faces passLab nextLab)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec dec0 isLaunch passLab_of)

open Tile.Construction.Passes.Fup.G4Rows (tileRowsG tileRowsG_length codeG labG_pass tlab tlab_occ luLab enc0_lu_lt portCode)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT allT_length tlab_eq)

theorem written_idS (b : Bool) : written idS b = b :=
  Tile.Construction.Passes.Lift.CopyFamily.identity_written b

theorem faceLaw_st (p : Parity) (b : Bool) (g : Ent) (hg : g ∈ ents p b (written idS b)) :
    FaceLaw (relabel (stL p b) g.t) g.ind := by
  have hF : Tile.Construction.Passes.Lift.Lift1J.ShapeFacts p b (written idS b) :=
      allShapes p b (written idS b)
  obtain ⟨hin, hface⟩ := hF.ent g hg
  intro e γ h
  simp only [relabel] at h
  cases hl : g.t e with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some l =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq, stL] at h
    subst h
    constructor
    · intro he
      subst he
      have hl' : l = inLab g := by
        rw [inFace_some hin] at hl
        exact (Option.some.inj hl).symm
      subst hl'
      exact (recv_in p idS b hF g hg).2
    · intro hne
      rcases hface e with hb | hind | ⟨l', hl', hcase⟩
      · rw [hl] at hb; exact absurd hb (by simp)
      · exact absurd hind hne
      · rw [hl] at hl'
        have hll := Option.some.inj hl'
        subst hll
        rcases hcase with ⟨-, n, hn, he, hln⟩ | ⟨hp, he⟩
        · show dirG (tag p idS b l) = e.opposite
          rw [hln, (recv_in p idS b hF n hn).2, he, Direction.opposite_opposite]
        · show dirG (tag p idS b l) = e.opposite
          rw [tag, dirG_tag_nonpriv _ _ _ _ _ hp, he, Direction.opposite_opposite]

theorem dirR_resetStart (p : Parity) : dirR (tagR p .D .resetStart) = ym := by
  cases p <;> decide +kernel

theorem dirFL_rtL (p : Parity) (l : LR) : dirFL (rtL p l) = dirR (tagR p .D l) := by
  unfold rtL
  split_ifs with h
  · subst h
    rw [dirR_resetStart]
    rfl
  · rfl

theorem faceLaw_rt (p : Parity) (g : EntR) (hg : g ∈ allE) :
    FaceLaw (relabel (rtL p) g.t) g.ind := by
  obtain ⟨hin, hface⟩ := faces_all g hg
  intro e γ h
  simp only [relabel] at h
  cases hl : g.t e with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some l =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rw [dirFL_rtL]
    constructor
    · intro he
      subst he
      have hl' : l = inLabR g := by
        rw [inFaceR g hin] at hl
        exact (Option.some.inj hl).symm
      subst hl'
      exact (recvR_in p .D g hg).2
    · intro hne
      rcases hface e with hb | hind | ⟨n, hn, he, hln⟩
      · rw [hl] at hb; exact absurd hb (by simp)
      · exact absurd hind hne
      · rw [hl] at hln
        have hll := Option.some.inj hln
        subst hll
        rw [(recvR_in p .D n hn).2, he, Direction.opposite_opposite]

theorem annotate_t : ∀ (pr : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1J.MoveL),
    (annotate pr L).map Ent.t = L.map Prod.snd
  | _, [] => rfl
  | pr, m :: rest => by
      simp only [annotate, List.map_cons]
      rw [annotate_t _ rest]

theorem annotateR_t : ∀ (pr : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    (annotateR pr L).map EntR.t = L.map Prod.snd
  | _, [] => rfl
  | pr, m :: rest => by
      simp only [annotateR, List.map_cons]
      rw [annotateR_t _ rest]

theorem route_entry (m : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : ∃ g ∈ allE, g.t = m.2 := by
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  simp only [List.mem_append] at hm
  rcases hm with (((h | h) | h) | h) | h
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ eT.map EntR.t by rw [eT, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sT g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ (eLo true).map EntR.t by rw [eLo, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sLt g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ eW.map EntR.t by rw [eW, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sW g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ (eLo false).map EntR.t by rw [eLo, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sLf g hg, e⟩
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp
      (show m.2 ∈ eH.map EntR.t by rw [eH, annotateR_t]; exact List.mem_map_of_mem h)
    exact ⟨g, sH g hg, e⟩

theorem opp_ne : ∀ d : Direction 3, d.opposite ≠ d := by decide

theorem faces_idx (t : PhysicalTile 3 FLab) (d : Direction 3) :
    (faces t).getD (Tile.Construction.Passes.Fup.Check.idx d) none = t d :=
  Stock.dir_cases (fun d => (faces t).getD (Tile.Construction.Passes.Fup.Check.idx d) none = t d)
      rfl rfl rfl rfl rfl rfl d

end Tile.Construction.Passes.Fup.G4Contact



end

-- source: Tile.Construction.Passes.Fup.TypedRows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces passLab)

open Tile.Construction.Passes.Fup.G4Rows (portCode luLab)

open Tile.Construction.Passes.Fup.G4Codec (isLaunch)

open Tile.Construction.Passes.Fup.G4Length (stationBitDep_length_even stationBitDep_length_odd templates0_length)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT templates0_eq len_s0e len_s0o tilesP_length_even)

open Tile.Construction.Passes.Fup.G4Anchor (keyT rk afdC allT_nodup)

open Tile.Construction.Passes.Fup.TypedTables (rowOf rowOf_lt rowOf_link entOf stationT firstT segT headT route_mem)

theorem templates0_nodup : templates0.Nodup := by
  rw [templates0_eq]
  exact List.Nodup.of_map keyF (by rw [List.map_map]; exact allT_nodup)

theorem row_lt_of_get {r : ℕ} {x : List (Option FLab)} (h : templates0[r]? = some x) : r < 876 := by
  rw [← templates0_length]
  refine Nat.lt_of_not_le fun hc => ?_
  rw [List.getElem?_eq_none hc] at h
  cases h

theorem route_mem_seg (p : Parity) (east : Bool) {m : MoveR} (hm : m ∈ LoR east ++ WR) :
    faces (relabel (rtL p) m.2) ∈ templates0 :=
  route_mem p m (by
    simp only [List.mem_append] at hm ⊢
    cases east <;> rcases hm with hm | hm <;> simp [hm])

theorem route_mem_HR (p : Parity) {m : MoveR} (hm : m ∈ HR) : faces (relabel (rtL p) m.2) ∈
    templates0 :=
  route_mem p m (by simp only [List.mem_append]; exact Or.inr hm)

end Tile.Construction.Passes.Fup.TypedRows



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

theorem shiftEntries_eq_map (n : ℕ) (l : List Entry) :
    shiftEntries n l = l.map (shiftEntry n) := (rfl)

theorem head?_shiftEntries (n : ℕ) (l : List Entry) :
    (shiftEntries n l).head? = l.head?.map (shiftEntry n) := by
  rw [shiftEntries_eq_map, List.head?_map]

end Tile.Construction.Passes.Fup.Tables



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

theorem headD_row_shift (n : ℕ) : ∀ l : List Entry, l ≠ [] →
    ((shiftEntries n l).headD (0, 0, 0, 0)).row = (l.headD (0, 0, 0, 0)).row + n
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem ne_nil_of_isEmpty {l : List Entry} (h : l.isEmpty = false) : l ≠ [] := by
  rintro rfl
  cases h

/-- Only the spine of the piece is read (no row). -/
theorem segTable_ne_nil (p east : Bool) : segTable 0 p east ≠ [] := by
  apply ne_nil_of_isEmpty
  cases p <;> cases east <;> decide +kernel

theorem headTable_zero_ne_nil (p : Bool) : headTable 0 p ≠ [] := by
  apply ne_nil_of_isEmpty
  cases p <;> decide +kernel

theorem segRow_shift (j : Fin 9) (p east : Bool) :
    segRow j p east = segRow 0 p east + 876 * j.val := by
  unfold segRow
  rw [segTable_shift j p east]
  exact headD_row_shift _ _ (segTable_ne_nil p east)

theorem headRow_shift (j : Fin 9) (p : Bool) :
    headRow j p = headRow 0 p + 876 * j.val := by
  unfold headRow
  rw [headTable_shift j p]
  exact headD_row_shift _ _ (headTable_zero_ne_nil p)

/-- A list's head is its head cell with its own row. -/
theorem head?_of_cell {l : List Entry} {c : ℤ × ℤ × ℤ} (h : l.head?.map Entry.cell = some c) :
    l.head? = some (c.1, c.2.1, c.2.2, (l.headD (0, 0, 0, 0)).row) := by
  cases l with
  | nil => cases h
  | cons e l =>
    have h' : e.cell = c := Option.some.inj h
    subst h'
    rfl

theorem segTable_head_cell_one : ∀ (p east : Bool),
    (segTable 0 p east).head?.map Entry.cell = some ((31 : ℤ), (8 : ℤ), (4 : ℤ)) := by
  decide +kernel

theorem segTable_head_one (p east : Bool) :
    (segTable 0 p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p east) :=
  head?_of_cell (segTable_head_cell_one p east)

theorem segTable_head : ∀ (j : Fin 9) (p east : Bool),
    (segTable j p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow j p east) := by
  intro j p east
  rw [segTable_shift j p east, head?_shiftEntries, segTable_head_one p east, segRow_shift j p east]
  rfl

theorem headTable_head_cell_one : ∀ p : Bool,
    (headTable 0 p).head?.map Entry.cell = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ)) := by
  decide +kernel

theorem headTable_head_one (p : Bool) :
    (headTable 0 p).head? = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow 0 p) :=
  head?_of_cell (headTable_head_cell_one p)

theorem headTable_head : ∀ (j : Fin 9) (p : Bool),
    (headTable j p).head? = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow j p) := by
  intro j p
  rw [headTable_shift j p, head?_shiftEntries, headTable_head_one p, headRow_shift j p]
  rfl

end Tile.Construction.Passes.Fup.RouteTables



end

-- source: Tile.Construction.Passes.Fup.RouteShiftBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

theorem rawRouteCheck_eq : ∀ (occupied : List Cell) (route : List Entry),
    rawRouteCheck occupied route = rawRouteCheckG stockR occupied route
  | _, [] => rfl
  | _, [_] => rfl
  | occupied, current :: next :: rest => by
      simp only [rawRouteCheck, rawRouteCheckG]
      rw [rawRouteCheck_eq (current.cell :: occupied) (next :: rest)]
      rfl

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.StockCodes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

/-- Strictly increasing lists with the same members are equal. -/
theorem eq_of_mem_iff : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: as, y :: bs, ha, hb, h => by
      rw [List.pairwise_cons] at ha hb
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).1 (List.mem_cons_self ..)) with e | hx
        · exact e
        rcases List.mem_cons.mp ((h y).2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        exact absurd (Nat.lt_trans (hb.1 x hx) (ha.1 y hy)) (Nat.lt_irrefl y)
      subst hxy
      rw [eq_of_mem_iff ha.2 hb.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
      · rcases List.mem_cons.mp ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ ha.1 z hz) (Nat.lt_irrefl x)
        · exact e
      · rcases List.mem_cons.mp ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ hb.1 z hz) (Nat.lt_irrefl x)
        · exact e

theorem stockR_fcode (s : ℕ) (d : Direction 3) :
    stockR s d = if fcode s d = 0 then #[] else
      indexBucket (directionRows d.opposite) (fcode s d) := by
  unfold stockR receiverIndices fcode
  rcases h : inventoryTileAt s d with _ | l <;> simp [faceCode]

/-- The bucket law of the computed receiver buckets
(`Tile.Construction.Passes.Fup.Stock.mem_directionRows`). -/
theorem mem_bucket (e : Direction 3) (u s : ℕ) :
    s ∈ (indexBucket (directionRows e) u).toList ↔ s < stockCount ∧ fcode s e = u := by
  rw [Array.mem_toList_iff]
  exact mem_directionRows e u s

/-- Every computed receiver bucket is increasing
(`Tile.Construction.Passes.Fup.Stock.directionRows_sorted`). -/
theorem bucket_inc (e : Direction 3) (u : ℕ) :
    (indexBucket (directionRows e) u).toList.Pairwise (· < ·) :=
  directionRows_sorted e u

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.StockG
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StockG

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Fup.G4Rows (codeG labG faceAt portCode codeG_lt stockRowsT_out tileRowsG tileRowsG_get? tileRowsG_length bucketG mem_bucketG bucketG_sorted)

open Tile.Construction.Passes.Fup.G4Faces (oppI recvG RowShiftG)

theorem faceCode_decodePort (c : ℕ) (h : c < 7889) : faceCode (decodePort c) = c := by
  cases c with
  | zero => rfl
  | succ n =>
    simp only [decodePort, dif_pos (show n < 7888 by omega)]
    rfl

theorem codeG_out (s i : ℕ) (hs : 7886 ≤ s) : codeG s i = 0 := by
  unfold codeG labG
  rw [stockRowsT_out s hs]
  cases i <;> rfl

/-- **The stock code of row `s` on `d` is the generator's code.** -/
theorem fcode_eq_codeG (s : ℕ) (d : Direction 3) : fcode s d = codeG s (idx d) := by
  unfold fcode inventoryTileAt tileRowArray
  rw [List.getElem?_toArray]
  by_cases hs : s < 7886
  · rw [tileRows, tileRowsG_get? s hs, Option.getD_some]
    unfold TileRow.toPhysical mk idx
    try dsimp only
    split_ifs <;> exact faceCode_decodePort _ (codeG_lt _ _)
  · rw [List.getElem?_eq_none (by rw [tileRows, tileRowsG_length]; omega),
      Option.getD_none, codeG_out s _ (by omega)]
    unfold TileRow.toPhysical mk blankTileRow
    try dsimp only
    split_ifs <;> rfl

theorem oppI_idx : ∀ d : Direction 3, oppI (idx d) = idx d.opposite := by decide

/-- **The receivers of a face are the generator bucket.** -/
theorem stockR_toList (s : ℕ) (d : Direction 3) : (stockR s d).toList = recvG s (idx d) := by
  rw [stockR_fcode, fcode_eq_codeG]
  unfold recvG
  by_cases h : codeG s (idx d) = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    apply eq_of_mem_iff (bucket_inc _ _) (bucketG_sorted _ _)
    intro x
    rw [mem_bucket, mem_bucketG, fcode_eq_codeG, oppI_idx]

end Tile.Construction.Passes.Fup.StockG



end

-- source: Tile.Construction.Passes.Fup.StepG
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StepG

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lft1Control (written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag tag' Ent ents relabel inLab allShapes recv_in inFace_some recvTile)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR tagR EntR allE inLabR recvR_in recvR inFaceR faces_all)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL dirFL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Rows (codeG c0 tlab tlab_occ luLab enc0_lu_lt codeG_base c0_cases codeG_decomp codeG_fan bucketG mem_bucketG bucketG_sorted)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT allT_length tlab_eq templates0_eq oppI recvG)

open Tile.Construction.Passes.Fup.G4Contact (FaceLaw faceLaw_st faceLaw_rt written_idS faces_idx route_entry annotate_t opp_ne)

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Fup.StockG (oppI_idx)

open Tile.Construction.Passes.Fup.TypedRows (templates0_nodup)

open Tile.Construction.Passes.Fup.RouteShift (eq_of_mem_iff)

theorem relabel_comp {α β δ : Type} (f : α → β) (g : β → δ) (t : PhysicalTile 3 α) :
    relabel g (relabel f t) = relabel (g ∘ f) t := by
  funext e
  simp only [relabel, Option.map_map]

theorem station_entry (p : Parity) (b : Bool) {u : PhysicalTile 3 FLab}
    (hu : u ∈ stationTiles p b) :
    ∃ g ∈ ents p b (written idS b), u = relabel (stL p b) g.t := by
  unfold stationTiles at hu
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
  have hm2 : m.2 ∈ (ents p b (written idS b)).map Ent.t := by
    rw [written_idS, ents, annotate_t]
    exact List.mem_map_of_mem hm
  obtain ⟨g, hg, hgt⟩ := List.mem_map.mp hm2
  exact ⟨g, hg, by rw [hgt]⟩

theorem route_entry' (p : Parity) {u : PhysicalTile 3 FLab} (hu : u ∈ routeTiles p) :
    ∃ g ∈ allE, u = relabel (rtL p) g.t := by
  unfold routeTiles at hu
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
  obtain ⟨g, hg, hgt⟩ := route_entry m hm
  exact ⟨g, hg, by rw [hgt]⟩

/-- **Every template tile is a station entry or a route entry.** -/
theorem allT_cases {u : PhysicalTile 3 FLab} (hu : u ∈ allT) :
    (∃ (p : Parity) (b : Bool), ∃ g ∈ ents p b (written idS b), u = relabel (stL p b) g.t) ∨
      (∃ p : Parity, ∃ g ∈ allE, u = relabel (rtL p) g.t) := by
  have hP : ∀ p : Parity, u ∈ tilesP p →
      (∃ (p : Parity) (b : Bool), ∃ g ∈ ents p b (written idS b), u = relabel (stL p b) g.t) ∨
        (∃ p : Parity, ∃ g ∈ allE, u = relabel (rtL p) g.t) := fun p h => by
    unfold tilesP at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl ⟨p, false, station_entry p false h⟩
      · exact Or.inl ⟨p, true, station_entry p true (List.mem_filter.mp h).1⟩
    · exact Or.inr ⟨p, route_entry' p h⟩
  unfold allT at hu
  rcases List.mem_append.mp hu with h | h
  · exact hP .even h
  · exact hP .odd h

theorem input_of_law {u : PhysicalTile 3 FLab} {ind e : Direction 3} {γ : FLab} (hF : FaceLaw u ind)
    (he : u e = some γ) (hd : dirFL γ = e) : e = ind := by
  by_contra hne
  have h2 := (hF e γ he).2 hne
  rw [hd] at h2
  exact opp_ne e h2.symm

theorem input_st {p : Parity} {b : Bool} {g : Ent} (hg : g ∈ ents p b (written idS b))
    {e : Direction 3}
    {γ : FLab} (he : relabel (stL p b) g.t e = some γ) (hd : dirFL γ = e) :
    γ = stL p b (inLab g) := by
  have hind := input_of_law (faceLaw_st p b g hg) he hd
  subst hind
  have hin := ((allShapes p b (written idS b)).ent g hg).1
  have h := he
  simp only [relabel, inFace_some hin, Option.map_some, Option.some.injEq] at h
  exact h.symm

theorem input_rt {p : Parity} {g : EntR} (hg : g ∈ allE) {e : Direction 3} {γ : FLab}
    (he : relabel (rtL p) g.t e = some γ) (hd : dirFL γ = e) : γ = rtL p (inLabR g) := by
  have hind := input_of_law (faceLaw_rt p g hg) he hd
  subst hind
  have h := he
  simp only [relabel, inFaceR g (faces_all g hg).1, Option.map_some, Option.some.injEq] at h
  exact h.symm

theorem rtL_reset (p : Parity) : rtL p .resetStart = .inl (tag p idS false .reset) := by
  unfold rtL
  rw [if_pos rfl]

theorem rtL_ne (p : Parity) (l : LR) (hl : l ≠ .resetStart) : rtL p l = .inr (tagR p .D l) := by
  unfold rtL
  rw [if_neg hl]

theorem rtL_inj {p p' : Parity} {l l' : LR} (h : rtL p l = rtL p' l') : p = p' ∧ l = l' := by
  by_cases hl : l = .resetStart <;> by_cases hl' : l' = .resetStart
  · subst hl
    subst hl'
    have h2 := congrArg rdrPar h
    rw [rtL_reset, rtL_reset] at h2
    exact ⟨Option.some.inj h2, rfl⟩
  · subst hl
    rw [rtL_reset, rtL_ne p' l' hl'] at h
    cases h
  · subst hl'
    rw [rtL_ne p l hl, rtL_reset] at h
    cases h
  · rw [rtL_ne p l hl, rtL_ne p' l' hl'] at h
    have h2 := Sum.inr.inj h
    exact ⟨congrArg Prod.fst h2, congrArg (fun x : GR => x.2.2) h2⟩

theorem noResetIn (p : Parity) (b : Bool) : noResetInB p b = true := by
  cases p <;> cases b <;> decide +kernel

theorem st_not_reset {p : Parity} {b : Bool} {g : Ent} (hg : g ∈ ents p b (written idS b)) :
    isResetL (stL p b (inLab g)) = false := by
  have h := List.all_eq_true.mp (noResetIn p b) g hg
  simpa using h

/-- **Two template tiles receiving the same label from the same face are equal.** -/
theorem tile_of_input {u₁ u₂ : PhysicalTile 3 FLab} (h₁ : u₁ ∈ allT) (h₂ : u₂ ∈ allT)
    {e : Direction 3}
    {γ : FLab} (hu₁ : u₁ e = some γ) (hu₂ : u₂ e = some γ) (hd : dirFL γ = e) : u₁ = u₂ := by
  rcases allT_cases h₁ with ⟨p₁, b₁, g₁, hg₁, rfl⟩ | ⟨p₁, g₁, hg₁, rfl⟩ <;>
    rcases allT_cases h₂ with ⟨p₂, b₂, g₂, hg₂, rfl⟩ | ⟨p₂, g₂, hg₂, rfl⟩
  · -- station, station
    have e₁ := input_st hg₁ hu₁ hd
    have e₂ := input_st hg₂ hu₂ hd
    have hlab : tag p₁ idS b₁ (inLab g₁) = tag p₂ idS b₂ (inLab g₂) :=
        Sum.inl.inj (e₁.symm.trans e₂)
    have r₁ := (recv_in p₁ idS b₁ (allShapes p₁ b₁ (written idS b₁)) g₁ hg₁).1
    have r₂ := (recv_in p₂ idS b₂ (allShapes p₂ b₂ (written idS b₂)) g₂ hg₂).1
    rw [hlab, r₂] at r₁
    have ht := Option.some.inj r₁
    show relabel (Sum.inl ∘ tag p₁ idS b₁) g₁.t = relabel (Sum.inl ∘ tag p₂ idS b₂) g₂.t
    rw [← relabel_comp, ← relabel_comp, ht]
  · -- station, route
    have e₁ := input_st hg₁ hu₁ hd
    have e₂ := input_rt hg₂ hu₂ hd
    have hr := st_not_reset hg₁
    rw [← e₁, e₂] at hr
    by_cases hl : inLabR g₂ = .resetStart
    · rw [hl, rtL_reset] at hr
      cases hr
    · have h := e₁.symm.trans e₂
      rw [rtL_ne p₂ _ hl] at h
      cases h
  · -- route, station
    have e₁ := input_rt hg₁ hu₁ hd
    have e₂ := input_st hg₂ hu₂ hd
    have hr := st_not_reset hg₂
    rw [← e₂, e₁] at hr
    by_cases hl : inLabR g₁ = .resetStart
    · rw [hl, rtL_reset] at hr
      cases hr
    · have h := e₂.symm.trans e₁
      rw [rtL_ne p₁ _ hl] at h
      cases h
  · -- route, route
    have e₁ := input_rt hg₁ hu₁ hd
    have e₂ := input_rt hg₂ hu₂ hd
    obtain ⟨hp, hl⟩ := rtL_inj (e₁.symm.trans e₂)
    subst hp
    have r₁ := (recvR_in p₁ .D g₁ hg₁).1
    have r₂ := (recvR_in p₁ .D g₂ hg₂).1
    rw [hl, r₂] at r₁
    have ht := Option.some.inj r₁
    have hc : ∀ g : EntR, relabel (rtL p₁) g.t =
        relabel (fun r : GR => rtL r.1 r.2.2) (relabel (tagR p₁ .D) g.t) := fun g => by
      rw [relabel_comp]
      rfl
    rw [hc g₁, hc g₂, ht]

/-- **A template row is determined by the label on its receiving face.** -/
theorem row_of_input {s s' : ℕ} (hs : s < 876) (hs' : s' < 876) {e : Direction 3} {γ : FLab}
    (h : tlab s (idx e) = some γ) (h' : tlab s' (idx e) = some γ) (hd : dirFL γ = e) : s = s' := by
  have hl : s < allT.length := by rw [allT_length]; exact hs
  have hl' : s' < allT.length := by rw [allT_length]; exact hs'
  rw [tlab_eq s _ hl, faces_idx] at h
  rw [tlab_eq s' _ hl', faces_idx] at h'
  have heq := tile_of_input (List.getElem_mem hl) (List.getElem_mem hl') h h' hd
  have hnd : allT.Nodup := by
    have h0 := templates0_nodup
    rw [templates0_eq] at h0
    exact h0.of_map faces
  have hpw := List.pairwise_iff_getElem.mp hnd
  rcases Nat.lt_trichotomy s s' with hlt | rfl | hgt
  · exact absurd heq (hpw _ _ hl hl' hlt)
  · rfl
  · exact absurd heq.symm (hpw _ _ hl' hl hgt)

theorem c0_of_tlab {r i : ℕ} (hr : r < 876) {γ : FLab} (h : tlab r i = some γ)
    (hl : isLaunch γ = false) :
    c0 r i = enc0 γ + 1 ∧ enc0 γ < 876 := by
  rcases c0_cases r i hr with ⟨h0, -⟩ | ⟨x, hx, -, hc, hlt⟩ | ⟨p, k, hx, -⟩
  · rw [h] at h0
    cases h0
  · rw [h] at hx
    cases hx
    exact ⟨hc, hlt⟩
  · rw [h] at hx
    cases hx
    cases hl

/-- A blank face has no receivers. -/
theorem recvG_blank {r i : ℕ} (hr : r < 876) (h : tlab r i = none) : recvG r i = [] := by
  unfold recvG
  rw [codeG_base r i hr, if_pos]
  unfold c0
  rw [h]
  rfl

/-- **The receivers of a producing face of a pass-`0` row are exactly the next template row.** -/
theorem recvG_step {r r' : ℕ} (hr : r < 876) (hr' : r' < 876) {d : Direction 3} {γ : FLab}
    (ha : tlab r (idx d) = some γ) (hl : isLaunch γ = false) (hdir : dirFL γ = d.opposite)
    (hb : tlab r' (idx d.opposite) = some γ) : recvG r (idx d) = [r'] := by
  obtain ⟨hc, hlt⟩ := c0_of_tlab hr ha hl
  obtain ⟨hc', -⟩ := c0_of_tlab hr' hb hl
  unfold recvG
  rw [codeG_base r _ hr, hc, if_neg (by omega), oppI_idx]
  apply eq_of_mem_iff (bucketG_sorted _ _) (List.pairwise_singleton _ _)
  intro s
  rw [mem_bucketG, List.mem_singleton]
  constructor
  · rintro ⟨hs, hcs⟩
    by_cases hfan : 7884 ≤ s
    · have hk : s - 7884 < 2 := by omega
      have h := codeG_fan (s - 7884) (idx d.opposite) hk
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · rcases codeG_decomp s (idx d.opposite) (by omega) with ⟨-, h⟩ | ⟨h0, -, h⟩ | ⟨-, -, h, -⟩
      · omega
      · have hs876 : s < 876 := by
          by_contra hge
          have : 1 ≤ s / 876 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
          omega
        have hmod : s % 876 = s := Nat.mod_eq_of_lt hs876
        have hdiv : s / 876 = 0 := Nat.div_eq_of_lt hs876
        rw [hmod, hdiv] at h
        have hc0 : c0 s (idx d.opposite) = enc0 γ + 1 := by omega
        rcases c0_cases s (idx d.opposite) hs876 with ⟨-, h'⟩ | ⟨x, hx, hxl, h', -⟩ | ⟨p, k, -, h'⟩
        · omega
        · have hxe : enc0 x = enc0 γ := by omega
          have hγ := (enc0_spec γ (tlab_occ r _ hr γ ha) hl).2
          have hxx := (enc0_spec x (tlab_occ s _ hs876 x hx) hxl).2
          have hxγ : x = γ := by rw [← hxx, hxe, hγ]
          subst hxγ
          exact row_of_input hs876 hr' hx hb hdir
        · have := enc0_lu_lt p.flip
          omega
      · omega
  · intro hs
    rw [hs]
    exact ⟨by omega, by rw [codeG_base r' _ hr', hc']⟩

end Tile.Construction.Passes.Fup.StepG



end

-- source: Tile.Construction.Passes.Fup.TemplateTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TemplateTables

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (directions)

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR TR LoR WR HR MoveR)

open Tile.Construction.Passes.Fup.TypedTables (rowOf rowOf_link entOf)

open Tile.Construction.Passes.Fup.TypedRows (launchIdx row_lt_of_get route_mem_seg route_mem_HR)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_base codeG_shift codeG_decomp codeG_fan bucketG mem_bucketG bucketG_sorted tlab_occ enc0_lu_lt)

open Tile.Construction.Passes.Fup.G4Faces (allT allT_length tlab_eq recvG)

open Tile.Construction.Passes.Fup.G4Contact (faces_idx)

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Fup.StockG (stockR_toList)

open Tile.Construction.Passes.Fup.StepG (recvG_step recvG_blank)

theorem segP_ent (p east : Bool) : (segP (par p) east).map ent = segTable 0 p east := by
  have h : (if east then segEastRaw 0 p else segWestRaw 0 p) =
      (LoR east ++ WR).map (entOf (-31) (rtL (par p))) := by
    cases p <;> cases east <;> rfl
  rw [segTable, h, segP]
  simp only [List.map_map]
  rfl

theorem headP_ent (p : Bool) : (headP (par p)).map ent = headTable 0 p := by
  have h : headRaw 0 p = HR.map (entOf 1 (rtL (par p))) := by cases p <;> rfl
  rw [headTable, h, headP]
  simp only [List.map_map]
  rfl

theorem route_tmpl {p : Parity} {l : List MoveR} (dx sx : ℤ)
    (hl : ∀ m ∈ l, faces (relabel (rtL p) m.2) ∈ templates0) :
    Tmpl ((l.map (pl dx (rtL p))).map (shP sx)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
  exact hl m hm

theorem segP_tmpl (p : Parity) (east : Bool) : Tmpl (segP p east) :=
  route_tmpl _ _ fun _ hm => route_mem_seg p east hm

theorem headP_tmpl (p : Parity) : Tmpl (headP p) :=
  route_tmpl _ _ fun _ hm => route_mem_HR p hm

theorem tmpl_append {L L' : List Pl} (h : Tmpl L) (h' : Tmpl L') : Tmpl (L ++ L') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

/-- **A template tile's faces are its row's labels.** -/
theorem tlab_rowOf {t : FTile} (h : faces t ∈ templates0) (d : Direction 3) :
    tlab (rowOf t) (idx d) = t d := by
  unfold tlab
  rw [List.getD_eq_getElem?_getD (l := templates0), rowOf_link t h, Option.getD_some]
  exact faces_idx t d

theorem rowOf_lt {t : FTile} (h : faces t ∈ templates0) : rowOf t < 876 :=
  row_lt_of_get (rowOf_link t h)

theorem stockR_of_recvG {s : ℕ} {d : Direction 3} {l : List ℕ} (h : recvG s (idx d) = l) :
    stockR s d = l.toArray := by
  apply Array.toList_inj.mp
  exact (stockR_toList s d).trans (h.trans (by simp))

theorem stepT_spec {a b : Pl} {d : Direction 3} (h : stepT a b d = true) :
    ∃ γ, a.2 d = some γ ∧ isLaunch γ = false ∧ dirFL γ = d.opposite ∧ b.2 d.opposite = some γ := by
  unfold stepT at h
  split at h
  · rename_i γ hγ
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨γ, hγ, h.1.1, h.1.2, h.2⟩
  · cases h

/-- **One step**: the receivers of the producing face are exactly the next tile's row. -/
theorem stockR_step {a b : Pl} (ha : faces a.2 ∈ templates0) (hb : faces b.2 ∈ templates0)
    {d : Direction 3} (h : stepT a b d = true) : stockR (rowOf a.2) d = #[rowOf b.2] := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := stepT_spec h
  apply stockR_of_recvG
  exact recvG_step (rowOf_lt ha) (rowOf_lt hb) (by rw [tlab_rowOf ha]; exact h1) h2 h3
    (by rw [tlab_rowOf hb]; exact h4)

theorem stockR_none {a : Pl} (ha : faces a.2 ∈ templates0) {d : Direction 3} (h : a.2 d = none) :
    stockR (rowOf a.2) d = #[] := by
  apply stockR_of_recvG
  exact recvG_blank (rowOf_lt ha) (by rw [tlab_rowOf ha]; exact h)

theorem walk_sound : ∀ (occupied : List Cell) (L : List Pl), Tmpl L →
    walkT occupied L = true → rawRouteCheckG stockR occupied (L.map ent) = true
  | _, [], _, _ => rfl
  | _, [_], _, _ => rfl
  | occupied, a :: b :: rest, hm, hw => by
      simp only [walkT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hw
      obtain ⟨⟨⟨⟨hn, hfree⟩, hs⟩, hall⟩, hrest⟩ := hw
      have ha := hm a (List.mem_cons_self ..)
      have hb := hm b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hstep := stockR_step ha hb hs
      have hrec := walk_sound (a.1 :: occupied) (b :: rest)
        (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hrest
      simp only [List.map_cons] at hrec ⊢
      simp only [rawRouteCheckG, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true]
      refine ⟨⟨⟨⟨hn, hfree⟩, hstep⟩, ?_⟩, hrec⟩
      intro d hd'
      rcases hall d hd' with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (stockR_none ha (Option.isNone_iff_eq_none.mp h))

/-- **A route check from its walk.** -/
theorem route_of_walk (occupied : List Cell) (L : List Pl) (R : List Entry) (hm : Tmpl L)
    (hR : L.map ent = R) (hw : walkT occupied L = true) : rawRouteCheck occupied R = true := by
  rw [rawRouteCheck_eq, ← hR]
  exact walk_sound occupied L hm hw

theorem exitOf_ent (l : List Pl) (c : Cell) (e : Entry) (h : (l.map ent).head? = some e) :
    (exitOf l c).map ent = [(c.1, c.2.1, c.2.2, e.row)] := by
  cases l with
  | nil => cases h
  | cons x l =>
    have hx : ent x = e := Option.some.inj h
    subst hx
    rfl

theorem exitOf_tmpl {l : List Pl} (hl : Tmpl l) (c : Cell) : Tmpl (exitOf l c) := by
  intro y hy
  cases l with
  | nil => cases hy
  | cons x l =>
    have hy' : y = (c, x.2) := List.mem_singleton.mp hy
    subst hy'
    exact hl x (List.mem_cons_self ..)

/-- **The pass-`0` segment route checks.** -/
theorem seg_route0_proof (p east final : Bool) (hw : segWalkB p east final = true) :
    rawRouteCheck [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      (segTable 0 p east ++ [segExit 0 p final]) = true := by
  refine route_of_walk _ (segRt p east final) _ ?_ ?_ hw
  · unfold segRt
    cases final
    · exact tmpl_append (segP_tmpl _ _) (exitOf_tmpl (segP_tmpl _ _) _)
    · exact tmpl_append (segP_tmpl _ _) (exitOf_tmpl (headP_tmpl _) _)
  · unfold segRt
    rw [List.map_append, segP_ent]
    congr 1
    cases final
    · exact exitOf_ent _ _ ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p false)
        (by rw [segP_ent]; exact segTable_head 0 p false)
    · exact exitOf_ent _ _ ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow 0 p)
        (by rw [headP_ent]; exact headTable_head 0 p)

end Tile.Construction.Passes.Fup.TemplateTables



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fup in
open Tile.Construction.Passes.Fup.TemplateTables in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace (directions) in
open Tile.Construction.Passes.Fup.PieceGenerated in
open Tile.Construction.Passes.Fup.Fup in
open Tile.Construction.Passes.Fup.Tables in
open Tile.Construction.Passes.Fup.RouteTables in
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey) in
open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR TR LoR WR HR MoveR) in
open Tile.Construction.Passes.Fup.TypedTables (rowOf entOf) in
open Tile.Construction.Passes.Fup.TypedRows (launchIdx) in
open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles faces) in
open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch) in
open Tile.Construction.Passes.Fup.G4Rows (tlab c0 luLab codeG bucketG) in
open Tile.Construction.Passes.Fup.G4Faces (allT recvG) in
open Tile.Construction.Passes.Fup.Check (idx) in
theorem solution :
    ∀ (p east final : Bool) (hw : segWalkB p east final = true),
    rawRouteCheck [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      (segTable 0 p east ++ [segExit 0 p final]) = true :=
  @Tile.Construction.Passes.Fup.TemplateTables.seg_route0_proof
end
