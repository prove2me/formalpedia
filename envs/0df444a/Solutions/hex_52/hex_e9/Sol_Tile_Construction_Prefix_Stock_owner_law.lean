-- Prove2me | solution 1 for Tile.Construction.Prefix.Stock.owner_law
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:36:15.232917+00:00
-- url     : https://prove2.me/submissions/1224bcb5-be8e-442b-a21a-5387ee427eb9

import Definitions.hex_51.hex_c3.Def_Tile_Construction_Prefix_Stock
import Mathlib.Tactic
import Mathlib.Data.List.Basic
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
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.KeyTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace KTree

variable {α : Type}

/-- `floor` returns an entry of the tree, with key at most the query (no ordering invariant
needed). -/
theorem floor_mem : ∀ {t : KTree α} {x : Nat} {e : Nat × α},
    t.floor x = some e → e ∈ t.toList ∧ e.1 ≤ x
  | .leaf, _, _, h => by simp [floor] at h
  | .node l k v r, x, e, h => by
    by_cases hx : x < k
    · rw [floor, if_pos hx] at h
      obtain ⟨h1, h2⟩ := floor_mem h
      exact ⟨by simp [toList, h1], h2⟩
    · rw [floor, if_neg hx] at h
      cases hr : r.floor x with
      | some e' =>
        simp only [hr, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := floor_mem hr
        exact ⟨by simp [toList, h1], h2⟩
      | none =>
        simp only [hr, Option.some.injEq] at h
        subst h
        exact ⟨by simp [toList], by show k ≤ x; omega⟩

end KTree

end Tile.Checker



end

-- source: Tile.Construction.Prefix.StockStates
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockStates

open Tile.Construction.Prefix.State

theorem wdec_wcode : ∀ (w : Word) (f : Nat), w.length ≤ f → wdec f (wcode w) = w
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | b :: w, 0, h => by simp at h
  | b :: w, f + 1, h => by
      have hw : w.length ≤ f := by simpa using h
      cases b
      · show wdec (f + 1) (2 * wcode w + 1) = false :: w
        simp only [wdec]
        have h1 : 2 * wcode w % 2 = 0 := by omega
        have h2 : 2 * wcode w / 2 = wcode w := by omega
        rw [h1, h2, wdec_wcode w f hw]; rfl
      · show wdec (f + 1) (2 * wcode w + 1 + 1) = true :: w
        simp only [wdec]
        have h1 : (2 * wcode w + 1) % 2 = 1 := by omega
        have h2 : (2 * wcode w + 1) / 2 = wcode w := by omega
        rw [h1, h2, wdec_wcode w f hw]; rfl

theorem prefix_length {words : Finset Word} (p : Prefix words) : p.1.length ≤ 5 := by
  obtain ⟨w, hw⟩ := p
  simp only [prefixes, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hw
  obtain ⟨v, -, k, hk, rfl⟩ := hw
  exact le_trans (List.length_take_le k v) (by omega)

theorem wcode_bound : ∀ (v : Word) (k : Nat), v.length ≤ k → wcode v + 1 < 2 ^ (k + 1)
  | [], k, _ => by
      show 0 + 1 < 2 ^ (k + 1)
      have := Nat.one_lt_two_pow (n := k + 1) (by omega)
      omega
  | a :: v, 0, hk => by simp at hk
  | a :: v, k + 1, hk => by
      have ih := wcode_bound v k (by simpa using hk)
      have e : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := Nat.pow_succ'
      cases a <;> simp only [wcode] <;> simp <;> omega

theorem wcode_lt {words : Finset Word} (p : Prefix words) : wcode p.1 < 63 := by
  have := wcode_bound p.1 5 (prefix_length p)
  simp at this
  omega

/-- Finite check over the 54 constructor kinds (not over the stock). -/
theorem kindDec_kindCode : ∀ k : Kind, kindDec (kindCode k) = some k := by decide

theorem kindCode_lt : ∀ k : Kind, kindCode k < 54 := by decide

theorem mkP_some {words : Finset Word} (p : Prefix words) (k : Prefix words → State) :
    mkP words p.1 k = some (k p) := by
  simp [mkP, p.2]

theorem mk_kind_word (s : State) : mk (kind s) (word s) = some s := by
  cases s <;> simp only [mk, kind, word, mkP_some]

theorem encS_of_decS (n : Nat) (s : State) (h : decS n = some s) : encS s = n := by
  unfold decS at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem word_lt (s : State) : wcode (word s) < 63 := by
  cases s <;> first | decide | exact wcode_lt _

theorem word_length (s : State) : (word s).length ≤ 5 := by
  cases s <;> simp only [word] <;> first | exact prefix_length _ | simp

theorem decS_encS (s : State) : decS (encS s) = some s := by
  have hl := word_lt s
  have hd : encS s / 63 = kindCode (kind s) := by unfold encS; omega
  have hm : encS s % 63 = wcode (word s) := by unfold encS; omega
  unfold decS
  rw [hd, hm, kindDec_kindCode]
  simp only [Option.bind_some, wdec_wcode _ 5 (word_length s), mk_kind_word, if_true]

theorem encS_lt (s : State) : encS s < 54 * 63 := by
  have h1 := kindCode_lt (kind s)
  have h2 := word_lt s
  unfold encS; omega

theorem mem_allStates (s : State) : s ∈ allStates := by
  unfold allStates
  exact List.mem_filterMap.mpr ⟨encS s, List.mem_range.mpr (encS_lt s), decS_encS s⟩

end Tile.Construction.Prefix.StockStates



end

-- source: Tile.Construction.Prefix.StockLabelLaw
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockNumbering

open Tile.Checker.IndexTree

/-- **Label law.** The pinned code `labOld` finds for a rule code maps back to it. -/
theorem labOld_some {x c : Nat} (h : labOld x = some c) : c < 107720 ∧ labNew c = x := by
  unfold labOld at h
  dsimp only at h
  obtain ⟨m, -, hm⟩ := Option.bind_eq_some_iff.mp h
  split at hm
  next hc => cases hm; exact hc
  next => cases hm

end Tile.Construction.Prefix.StockNumbering



end

-- source: Tile.Construction.Prefix.StockLabels
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockLabels

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.StockStates

theorem n2b_b2n (b : Bool) : n2b (b2n b) = b := by cases b <;> rfl

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

theorem n2b_mul2 (x : Nat) (b : Bool) : n2b (x * 2 + b2n b) = b := by
  cases b <;> simp [n2b, b2n]

theorem fin2_mul2 (x : Nat) (e : Fin 2) : fin2 (x * 2 + e.val) = e := by
  apply Fin.ext; simp only [fin2]; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))

theorem encPS_lt (p : Bool) (s : State) : encPS p s < 2 * stateRadix := by
  have := encS_lt s; have := b2n_le p; unfold encPS; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))

theorem decPS_encPS (p : Bool) (s : State) : decPS (encPS p s) = some (p, s) := by
  have hs := encS_lt s
  have hb := b2n_le p
  have hm : encPS p s % stateRadix = encS s := by unfold encPS; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  have hd : encPS p s / stateRadix = b2n p := by unfold encPS; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  simp only [decPS, hm, hd, decS_encS, n2b_b2n, Option.map_some]

theorem decPS_div (p : Bool) (s : State) (k r : Nat) (hr : r < k) :
    decPS ((encPS p s * k + r) / k) = some (p, s) := by
  rw [show (encPS p s * k + r) / k = encPS p s by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))), Nat.div_eq_of_lt hr, Nat.zero_add]]
  exact decPS_encPS p s

theorem decTr_encTr (tr : Transition) : decTr (encTr tr) = some tr := by
  obtain ⟨p, s, r, w, t⟩ := tr
  have ht := encS_lt t
  have hp := encPS_lt p s
  have hr := b2n_le r
  have hw := b2n_le w
  have h4 : encTr ⟨p, s, r, w, t⟩ / stateRadix / 4 = encPS p s := by
      unfold encTr; dsimp only; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  have hm : encTr ⟨p, s, r, w, t⟩ % stateRadix = encS t := by unfold encTr; dsimp only; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  have h2 : encTr ⟨p, s, r, w, t⟩ / stateRadix / 2 = encPS p s * 2 + b2n r := by
    unfold encTr; dsimp only; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  have h1 : encTr ⟨p, s, r, w, t⟩ / stateRadix = (encPS p s * 2 + b2n r) * 2 + b2n w := by
    unfold encTr; dsimp only; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  simp only [decTr]
  rw [h4, h2, hm, h1]
  simp only [decPS_encPS, decS_encS, n2b_mul2]

theorem decTr_div (tr : Transition) (k r : Nat) (hr : r < k) :
    decTr ((encTr tr * k + r) / k) = some tr := by
  rw [show (encTr tr * k + r) / k = encTr tr by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))), Nat.div_eq_of_lt hr, Nat.zero_add]]
  exact decTr_encTr tr

theorem decStoreEdge_enc (x : Nat) (e : StoreEdge) : decStoreEdge (x * 3 + encStoreEdge e) = e := by
  cases e <;> simp [decStoreEdge, encStoreEdge]

theorem decNorth_encNorth (p : NorthPort) (h : smallN p = true) :
    decNorth (encNorth p).1 (encNorth p).2 = some p := by
  cases p with
  | lo p s n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decPS_div p s natRadix n h, Option.map_some]
    congr 2; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  | ln p s e =>
    simp only [encNorth, decNorth, decPS_div p s 2 e.val e.isLt, Option.map_some, fin2_mul2]
  | bi p s => simp only [encNorth, decNorth, Nat.div_one, decPS_encPS, Option.map_some]
  | cp p s => simp only [encNorth, decNorth, Nat.div_one, decPS_encPS, Option.map_some]
  | branch p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))),
      Option.map_some, n2b_mul2]
  | q p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))),
      Option.map_some, n2b_mul2]
  | d p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))),
      Option.map_some, n2b_mul2]
  | sa p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))),
      Option.map_some, n2b_mul2]
  | store tr e =>
    simp only [encNorth, decNorth, decTr_div tr 3 (encStoreEdge e) (by cases e <;> decide),
      Option.map_some, decStoreEdge_enc]
  | northPath tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  | evenJog tr e => simp only [encNorth, decNorth, decTr_div tr 2 e.val e.isLt, Option.map_some,
      fin2_mul2]
  | evenDrop tr e => simp only [encNorth, decNorth, decTr_div tr 2 e.val e.isLt, Option.map_some,
      fin2_mul2]
  | oddRepair tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  | returnPath tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  | bridge tr k o =>
    have hk := k.isLt
    have ho := b2n_le o
    have h4 : ((encTr tr * 2 + k.val) * 2 + b2n o) / 4 = encTr tr := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h2 : ((encTr tr * 2 + k.val) * 2 + b2n o) / 2 = encTr tr * 2 + k.val := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    simp only [encNorth, decNorth, h4, h2, decTr_encTr, Option.map_some, fin2_mul2, n2b_mul2]

theorem decPort_encPort (port : GuidePort) : decPort (encPort port) = port := by
  cases port with
  | entrance => rfl
  | edge i =>
    simp [decPort, encPort, i.isLt]
  | fork => rfl

theorem decKey_encKey (k : ResetKey) : decKey (encKey k) = some k := by
  cases k with
  | complete => rfl
  | dormant s => simp [decKey, encKey, decS_encS]

/-- **The codec law**: `dec` inverts `enc` on small labels. -/
theorem decF_enc : ∀ (l : Label) (f : Nat), smallF f l = true → decF f (enc l) = some l := by
  intro l
  induction l with
  | north port =>
    intro f h
    have htag : (encNorth port).1 < 15 := by cases port <;> simp [encNorth]
    have h1 : ((encNorth port).1 + 32 * (encNorth port).2) % 32 = (encNorth port).1 := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h2 : ((encNorth port).1 + 32 * (encNorth port).2) / 32 = (encNorth port).2 := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have hs : smallN port = true := by simpa [smallF] using h
    unfold decF
    simp only [enc, h1, h2]
    rw [if_pos htag, decNorth_encNorth port hs]
    rfl
  | downDown l ih =>
    intro f h
    cases f with
    | zero => simp [smallF] at h
    | succ f =>
      have h1 : (15 + 32 * enc l) % 32 = 15 := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
      have h2 : (15 + 32 * enc l) / 32 = enc l := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
      unfold decF
      simp only [enc, h1, h2]
      simp only [Nat.lt_irrefl, if_false, if_true]
      rw [ih f (by simpa [smallF] using h)]
      rfl
  | entryRoute => intro f _; unfold decF; simp [enc]
  | guide p t port =>
    intro f _
    have hp : encPort port < 64 := by
      cases port with
      | entrance => decide
      | edge i => have := i.isLt; simp only [encPort]; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
      | fork => decide
    have h1 : (17 + 32 * (encPS p t * 64 + encPort port)) % 32 = 17 := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h2 : (17 + 32 * (encPS p t * 64 + encPort port)) / 32 = encPS p t * 64 + encPort port := by
        ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h3 : (encPS p t * 64 + encPort port) % 64 = encPort port := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    unfold decF
    simp only [enc, h1, h2]
    simp [decPS_div p t 64 _ hp, h3, decPort_encPort]
  | resetStart p key =>
    intro f _
    have hb := b2n_le p
    have h1 : (18 + 32 * (encKey key * 2 + b2n p)) % 32 = 18 := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h2 : (18 + 32 * (encKey key * 2 + b2n p)) / 32 = encKey key * 2 + b2n p := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h3 : (encKey key * 2 + b2n p) / 2 = encKey key := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    unfold decF
    simp only [enc, h1, h2]
    simp [h3, decKey_encKey, n2b_mul2]
  | doubleIn p s b =>
    intro f _
    have hb := b2n_le b
    have h1 : (19 + 32 * (encPS p s * 2 + b2n b)) % 32 = 19 := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h2 : (19 + 32 * (encPS p s * 2 + b2n b)) / 32 = encPS p s * 2 + b2n b := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    unfold decF
    simp only [enc, h1, h2]
    simp [decPS_div p s 2 (b2n b) (by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))), n2b_mul2]
  | doubleOut p s b =>
    intro f _
    have hb := b2n_le b
    have h1 : (20 + 32 * (encPS p s * 2 + b2n b)) % 32 = 20 := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h2 : (20 + 32 * (encPS p s * 2 + b2n b)) / 32 = encPS p s * 2 + b2n b := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    unfold decF
    simp only [enc, h1, h2]
    simp [decPS_div p s 2 (b2n b) (by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))), n2b_mul2]
  | doubleEdge p s b i =>
    intro f _
    have hb := b2n_le b
    have hi := i.isLt
    have h1 : (21 + 32 * ((encPS p s * 2 + b2n b) * 29 + i.val)) % 32 = 21 := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h2 : (21 + 32 * ((encPS p s * 2 + b2n b) * 29 + i.val)) / 32 =
        (encPS p s * 2 + b2n b) * 29 + i.val := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h3 : ((encPS p s * 2 + b2n b) * 29 + i.val) / 29 = encPS p s * 2 + b2n b := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h4 : ((encPS p s * 2 + b2n b) * 29 + i.val) % 29 = i.val := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    unfold decF
    simp only [enc, h1, h2]
    simp [h3, h4, decPS_div p s 2 (b2n b) (by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))), n2b_mul2]
  | markIn p t =>
    intro f _
    have h1 : (22 + 32 * encPS p t) % 32 = 22 := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h2 : (22 + 32 * encPS p t) / 32 = encPS p t := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    unfold decF
    simp only [enc, h1, h2]
    simp [decPS_encPS]
  | markEdge p t i =>
    intro f h
    have hi : i < natRadix := by cases f <;> simpa [smallF] using h
    have h1 : (23 + 32 * (encPS p t * natRadix + i % natRadix)) % 32 = 23 := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h2 : (23 + 32 * (encPS p t * natRadix + i % natRadix)) / 32 = encPS p t * natRadix +
        i := by
      rw [Nat.mod_eq_of_lt hi]; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h3 : (encPS p t * natRadix + i) % natRadix = i := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    unfold decF
    simp only [enc, h1, h2]
    simp [decPS_div p t natRadix i hi, h3]
  | backwriteIn => intro f _; unfold decF; simp [enc]
  | backwriteEdge i =>
    intro f _
    have hi := i.isLt
    have h1 : (25 + 32 * i.val) % 32 = 25 := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h2 : (25 + 32 * i.val) / 32 = i.val := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    unfold decF
    simp only [enc, h1, h2]
    simp [hi]
  | backwriteResume => intro f _; unfold decF; simp [enc]

theorem dec_enc (l : Label) (h : small l = true) : dec (enc l) = some l := decF_enc l 2 h

end Tile.Construction.Prefix.StockLabels



end

-- source: Tile.Construction.Prefix.StockProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockProbe

open Tile.Construction.Prefix.StockStates (wcode wdec wdec_wcode wcode_lt prefix_length)

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStore

open Tile.Construction.Prefix.ProbeStationShift Tile.Construction.Prefix.ProbeStation

theorem mkQ_some {words : Finset Word} (p : Prefix words) (k : Prefix words → PState) :
    mkQ words p.1 k = some (k p) := by
  simp [mkQ, p.2]

theorem word_lt (s : PState) : wcode (word s) < 63 := by
  cases s <;> first | exact wcode_lt _ | simp [word, wcode]

theorem word_length (s : PState) : (word s).length ≤ 5 := by
  cases s <;> simp only [word] <;> first | exact prefix_length _ | simp

theorem mk_kind_word (s : PState) : mk (kindCode s) (word s) = some s := by
  cases s with
  | done b => cases b <;> rfl
  | digits1 b p => cases b <;> simp [mk, kindCode, word, mkQ_some]
  | ending b p => cases b <;> simp [mk, kindCode, word, mkQ_some]
  | _ => simp [mk, kindCode, word, mkQ_some]

theorem kindCode_lt (s : PState) : kindCode s < 10 := by
  cases s <;> simp only [kindCode] <;> (try split_ifs) <;> omega

theorem decP_encP (s : PState) : decP (encP s) = some s := by
  have hl := word_lt s
  have hd : encP s / 63 = kindCode s := by unfold encP; omega
  have hm : encP s % 63 = wcode (word s) := by unfold encP; omega
  unfold decP
  rw [hd, hm, wdec_wcode _ 5 (word_length s), mk_kind_word]
  simp

theorem encP_lt (s : PState) : encP s < 10 * 63 := by
  have := kindCode_lt s
  have := word_lt s
  unfold encP; omega

theorem mem_allStates (s : PState) : s ∈ allStates :=
  List.mem_filterMap.mpr ⟨encP s, List.mem_range.mpr (encP_lt s), decP_encP s⟩

theorem mem_storeBridgeRows {p : Bool} {s : PState} {b : Bool} {i : Nat} {q : Position 3}
    {t : PhysicalTile 3 Label} (hi : (rawStorePiece p s b)[i]? = some (q, t))
    (hq : q = pos (storeX p) (sourceStoreY (step s b).1 - 1) 2 ∨
      q = pos (storeX p) (sourceStoreY (step s b).1) 2) :
    Row.store p s b i ∈ storeBridgeRows p s b := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hlt, ?_⟩)
  simp only [hi]
  rw [if_pos hq]

theorem mem_retBridgeRows {p : Bool} {s : PState} {b : Bool} {i : Nat}
    (hi : i < (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p (step s b).1).length)
    (hc : crossesDown p (step s b).1 ⟨i, hi⟩ = true ∨ crossesIn p (step s b).1 ⟨i, hi⟩ = true) :
    Row.ret p s b i ∈ retBridgeRows p s b := by
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)
  rw [dif_pos hi, if_pos (by rcases hc with hc | hc <;> simp [hc])]

theorem mem_transitions (p : Bool) (s : PState) (b : Bool) : (p, s, b) ∈ transitions := by
  unfold transitions
  refine List.mem_flatMap.mpr ⟨p, by cases p <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨s, mem_allStates s, ?_⟩
  cases b <;> simp

theorem mem_preds (p : Bool) (s : PState) (b : Bool) : (s, b) ∈ preds p (step s b).2 := by
  unfold preds
  exact List.mem_map.mpr ⟨(p, s, b), List.mem_filter.mpr ⟨mem_transitions p s b, by simp⟩, rfl⟩

theorem pre_cand (p : Bool) (s : PState) (r : Fin 5) (e : Direction 3) (l : Label)
    (h : tile (.pre p s r) e = some l) : Row.pre p s r ∈ cand l := by
  simp only [tile] at h
  unfold preRole at h
  split_ifs at h <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;> ((
                                                                                     first
                                                                                         | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                                         | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                                            (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))

theorem branch_cand (p : Bool) (s : PState) (b : Bool) (r : Fin 3) (e : Direction 3) (l : Label)
    (h : tile (.branch p s b r) e = some l) : Row.branch p s b r ∈ cand l := by
  simp only [tile] at h
  unfold branchRole at h
  split_ifs at h <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;> ((
                                                                                     first
                                                                                         | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                                         | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                                            (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))

theorem storeLen_odd (s : PState) (b : Bool) :
    storeLen true s b = northRunCount b (step s b).1 + 10 := by
  simp [storeLen, rawStorePiece, oddTerminal]

theorem storeLen_even (s : PState) (b : Bool) :
    storeLen false s b = northRunCount b (step s b).1 + 8 := by
  simp [storeLen, rawStorePiece, evenTerminal] <;> omega

theorem store_mem_storeRows {p : Bool} {s : PState} {b : Bool} {i : Nat} {q : Position 3}
    {t : PhysicalTile 3 Label} (hi : (rawStorePiece p s b)[i]? = some (q, t)) :
    Row.store p s b i ∈ storeRows p s b := by
  have := (List.getElem?_eq_some_iff.mp hi).1
  simp [storeRows, storeLen]
  omega

/-- Raw store tiles, odd parity. -/
theorem rawStore_cand_odd (s : PState) (b : Bool) (i : Nat) (q : Position 3)
    (t : PhysicalTile 3 Label)
    (hi : (rawStorePiece true s b)[i]? = some (q, t)) {e : Direction 3} {l : Label}
    (h : t e = some l) : Row.store true s b i ∈ cand l := by
  have hk := storeLen_odd s b
  have hmem := store_mem_storeRows hi
  simp only [rawStorePiece, if_true, List.cons_append, List.nil_append] at hi
  match i, hi with
  | 0, hi =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [startTile, if_true, tile2] at h
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  | 1, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [startSecondTile, tile2] at h
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  | 2, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [bridgeStartTile, tile2] at h
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  | 3, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [northCornerTile, tile2] at h
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  | j + 4, hi =>
    simp only [List.getElem?_cons_succ] at hi
    by_cases hj : j < northRunCount b (step s b).1
    · rw [List.getElem?_append_left (by simpa using hj)] at hi
      simp at hi
      obtain ⟨a, ha, -, rfl⟩ := hi
      obtain ⟨_, ha⟩ := List.getElem?_eq_some_iff.mp ha
      simp only [List.getElem_finRange] at ha
      subst ha
      simp only [northRunTile, tile2] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                             | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
    · obtain ⟨m, rfl⟩ : ∃ m, j = northRunCount b (step s b).1 + m :=
        ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
      rw [List.getElem?_append_right (by simp)] at hi
      simp [oddTerminal] at hi
      match m, hi with
      | 0, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 1, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 2, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 3, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 4, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 5, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | _ + 6, hi => simp at hi

/-- Raw store tiles, even parity. -/
theorem rawStore_cand_even (s : PState) (b : Bool) (i : Nat) (q : Position 3)
    (t : PhysicalTile 3 Label)
    (hi : (rawStorePiece false s b)[i]? = some (q, t)) {e : Direction 3} {l : Label}
    (h : t e = some l) : Row.store false s b i ∈ cand l := by
  have hk := storeLen_even s b
  have hmem := store_mem_storeRows hi
  simp only [rawStorePiece, Bool.false_eq_true, if_false, List.cons_append, List.nil_append] at hi
  match i, hi with
  | 0, hi =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [startTile, Bool.false_eq_true, if_false, tile2] at h
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  | 1, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [bridgeStartTile, tile2] at h
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  | 2, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [northCornerTile, tile2] at h
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  | j + 3, hi =>
    simp only [List.getElem?_cons_succ] at hi
    by_cases hj : j < northRunCount b (step s b).1
    · rw [List.getElem?_append_left (by simpa using hj)] at hi
      simp at hi
      obtain ⟨a, ha, -, rfl⟩ := hi
      obtain ⟨_, ha⟩ := List.getElem?_eq_some_iff.mp ha
      simp only [List.getElem_finRange] at ha
      subst ha
      simp only [northRunTile, tile2] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                             | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
    · obtain ⟨m, rfl⟩ : ∃ m, j = northRunCount b (step s b).1 + m :=
        ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
      rw [List.getElem?_append_right (by simp)] at hi
      simp [evenTerminal] at hi
      match m, hi with
      | 0, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 1, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 2, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 3, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 4, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | _ + 5, hi => simp at hi

theorem store_cand (p : Bool) (s : PState) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.store p s b i) e = some l) : Row.store p s b i ∈ cand l := by
  simp only [tile, storeTile] at h
  rcases hr : (rawStorePiece p s b)[i]? with _ | ⟨q, t⟩ <;> simp only [hr] at h
  · simp [blank] at h
  · have hmem := store_mem_storeRows hr
    simp only [shiftedStoreTile] at h
    split_ifs at h with hb1 hb2
    · cases h; simpa [cand, candNorth, transition] using mem_storeBridgeRows hr (Or.inl hb1.1)
    · cases h; simpa [cand, candNorth, transition] using mem_storeBridgeRows hr (Or.inr hb2.1)
    · cases p
      · exact rawStore_cand_even s b i q t hr h
      · exact rawStore_cand_odd s b i q t hr h

theorem storeBridge_cand (p : Bool) (s : PState) (b : Bool) (e : Direction 3) (l : Label)
    (h : tile (.storeBridge p s b) e = some l) : Row.storeBridge p s b ∈ cand l := by
  simp only [tile, storeBridge, tile2] at h
  split_ifs at h <;> cases h <;> simp [cand, candNorth, storeBridgeRows, transition]

theorem ret_cand (p : Bool) (s : PState) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.ret p s b i) e = some l) : Row.ret p s b i ∈ cand l := by
  simp only [tile, retTile] at h
  split_ifs at h with hi
  · have hmem : Row.ret p s b i ∈ retRows p s b := by simp [retRows, retLen]; omega
    simp only [shiftedReturnTile] at h
    split_ifs at h with hc1 hc2
    · cases h; simpa [cand, candNorth, transition] using mem_retBridgeRows hi (Or.inl hc1.1)
    · cases h; simpa [cand, candNorth, transition] using mem_retBridgeRows hi (Or.inr hc2.1)
    · simp only [Tile.Construction.Prefix.ProbeNativeReturn.returnTile] at h
      split_ifs at h <;> cases h
      · ((
            first
                | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                   (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      · ((
            first
                | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                   (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      · simp only [cand, candNorth, List.mem_append, List.mem_map]
        right
        exact ⟨(s, b), mem_preds p s b, by simp [retLen]; omega⟩
  · simp [blank] at h

theorem retBridge_cand (p : Bool) (s : PState) (b : Bool) (e : Direction 3) (l : Label)
    (h : tile (.retBridge p s b) e = some l) : Row.retBridge p s b ∈ cand l := by
  simp only [tile, returnBridge, tile2] at h
  split_ifs at h <;> cases h <;> simp [cand, candNorth, retBridgeRows, transition]

theorem lo_cand (p : Bool) (t : PState) (k : Fin 3) (e : Direction 3) (l : Label)
    (h : tile (.lo p t k) e = some l) : Row.lo p t k ∈ cand l := by
  have hk := k.isLt
  cases p <;>
    simp only [tile, loTile, Bool.false_or, Bool.true_or, if_true, decide_eq_true_eq,
      Bool.false_eq_true, if_false] at h <;>
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))

theorem guide_cand (p : Bool) (t : PState) (i : Fin 63) (e : Direction 3) (l : Label)
    (h : tile (.guide p t i) e = some l) : Row.guide p t i ∈ cand l := by
  have hi := i.isLt
  simp only [tile, Tile.Construction.Prefix.ProbeGuide.guideTile] at h
  split_ifs at h <;> cases h
  · unfold Tile.Construction.Prefix.ProbeGuide.incoming; split_ifs <;> ((
                                                                           first
                                                                               | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                               | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                                  (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  · unfold Tile.Construction.Prefix.ProbeGuide.outgoing; split_ifs <;> ((
                                                                           first
                                                                               | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                               | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                                  (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))

theorem fork_cand (p : Bool) (t : PState) (e : Direction 3) (l : Label)
    (h : tile (.fork p t) e = some l) : Row.fork p t ∈ cand l := by
  simp only [tile, forkTileOf] at h
  split_ifs at h <;> cases h
  · simp [cand, candGuide]
  · simp [cand, candNorth]
  · simp only [cand, resetKey]
    split <;> simp [keyState]

/-- **The PROBE6 owner law.** -/
theorem tile_cand (r : Row) (e : Direction 3) (l : Label) (h : tile r e = some l) : r ∈ cand l := by
  cases r with
  | pre p s i => exact pre_cand p s i e l h
  | branch p s b i => exact branch_cand p s b i e l h
  | store p s b i => exact store_cand p s b i e l h
  | storeBridge p s b => exact storeBridge_cand p s b e l h
  | ret p s b i => exact ret_cand p s b i e l h
  | retBridge p s b => exact retBridge_cand p s b e l h
  | lo p t k => exact lo_cand p t k e l h
  | guide p t i => exact guide_cand p t i e l h
  | fork p t => exact fork_cand p t e l h

theorem cand_eq (l : Label) : cand l = candCore l ++ predsPart l := by
  cases l with
  | north port => cases port <;> first | rfl | exact (List.append_nil _).symm
  | _ => exact (List.append_nil _).symm

theorem predsPart_ret {l : Label} {r : Row} (h : r ∈ predsPart l) :
    ∃ p s b, r = .ret p s b (retLen p s b - 1) := by
  cases l with
  | north port =>
    cases port <;> simp only [predsPart, predsNorth, List.not_mem_nil] at h
    obtain ⟨sb, -, rfl⟩ := List.mem_map.mp h
    exact ⟨_, sb.1, sb.2, rfl⟩
  | _ => simp [predsPart] at h

theorem lastFace (p w : Bool) (i : Fin (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p
    w).length)
    (h : ¬ i.val + 1 < (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p w).length) :
    Tile.Construction.Prefix.ProbeNativeReturn.toward
        (Tile.Construction.Prefix.ProbeNativeReturn.returnPoint p w i)
      (Tile.Construction.Prefix.ProbeNativeReturn.successor p w i) = xp := by
  revert i h
  cases p <;> cases w <;> decide

theorem ret_face_xp (p : Bool) (s : PState) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.ret p s b i) e = some l) (hp : predsPart l ≠ []) : e = xp := by
  simp only [tile, retTile] at h
  split_ifs at h with hi
  · simp only [shiftedReturnTile] at h
    split_ifs at h with hc1 hc2
    · cases h; exact (hp rfl).elim
    · cases h; exact (hp rfl).elim
    · simp only [Tile.Construction.Prefix.ProbeNativeReturn.returnTile] at h
      split_ifs at h with h5 h6 h7 <;> cases h
      · exact (hp rfl).elim
      · exact (hp rfl).elim
      · subst h6; exact lastFace _ _ _ h7
  · simp [blank] at h

/-- **The PROBE6 owner law by face.** -/
theorem tile_cand_face (r : Row) (e : Direction 3) (l : Label) (h : tile r e = some l) :
    r ∈ candCore l ∨ (e = xp ∧ r ∈ predsPart l) := by
  have hc := tile_cand r e l h
  rw [cand_eq, List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inl hc
  · obtain ⟨p, s, b, rfl⟩ := predsPart_ret hc
    exact Or.inr ⟨ret_face_xp p s b _ e l h (List.ne_nil_of_mem hc), hc⟩

end Tile.Construction.Prefix.StockProbe



end

-- source: Tile.Construction.Prefix.StockProbeLabels
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockProbeLabels

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.StockProbe (PState encP decP encP_lt decP_encP)

theorem n2b_b2n (b : Bool) : n2b (b2n b) = b := by cases b <;> rfl

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

theorem n2b_mul2 (x : Nat) (b : Bool) : n2b (x * 2 + b2n b) = b := by
  cases b <;> simp [n2b, b2n]

theorem fin2_mul2 (x : Nat) (e : Fin 2) : fin2 (x * 2 + e.val) = e := by
  apply Fin.ext; simp only [fin2]; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))

theorem encPS_lt (p : Bool) (s : PState) : encPS p s < 2 * stateRadix := by
  have := encP_lt s; have := b2n_le p; unfold encPS; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))

theorem decPS_encPS (p : Bool) (s : PState) : decPS (encPS p s) = some (p, s) := by
  have hs := encP_lt s
  have hb := b2n_le p
  have hm : encPS p s % stateRadix = encP s := by unfold encPS; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  have hd : encPS p s / stateRadix = b2n p := by unfold encPS; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  simp only [decPS, hm, hd, decP_encP, n2b_b2n, Option.map_some]

theorem decPS_div (p : Bool) (s : PState) (k r : Nat) (hr : r < k) :
    decPS ((encPS p s * k + r) / k) = some (p, s) := by
  rw [show (encPS p s * k + r) / k = encPS p s by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))), Nat.div_eq_of_lt hr, Nat.zero_add]]
  exact decPS_encPS p s

theorem decTr_encTr (tr : Transition) : decTr (encTr tr) = some tr := by
  obtain ⟨p, s, r, w, t⟩ := tr
  have ht := encP_lt t
  have hp := encPS_lt p s
  have hr := b2n_le r
  have hw := b2n_le w
  have h4 : encTr ⟨p, s, r, w, t⟩ / stateRadix / 4 = encPS p s := by
      unfold encTr; dsimp only; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  have hm : encTr ⟨p, s, r, w, t⟩ % stateRadix = encP t := by unfold encTr; dsimp only; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  have h2 : encTr ⟨p, s, r, w, t⟩ / stateRadix / 2 = encPS p s * 2 + b2n r := by
    unfold encTr; dsimp only; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  have h1 : encTr ⟨p, s, r, w, t⟩ / stateRadix = (encPS p s * 2 + b2n r) * 2 + b2n w := by
    unfold encTr; dsimp only; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  simp only [decTr]
  rw [h4, h2, hm, h1]
  simp only [decPS_encPS, decP_encP, n2b_mul2]

theorem decTr_div (tr : Transition) (k r : Nat) (hr : r < k) :
    decTr ((encTr tr * k + r) / k) = some tr := by
  rw [show (encTr tr * k + r) / k = encTr tr by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))), Nat.div_eq_of_lt hr, Nat.zero_add]]
  exact decTr_encTr tr

theorem decStoreEdge_enc (x : Nat) (e : StoreEdge) : decStoreEdge (x * 3 + encStoreEdge e) = e := by
  cases e <;> simp [decStoreEdge, encStoreEdge]

theorem decNorth_encNorth (p : NorthPort) (h : smallN p = true) :
    decNorth (encNorth p).1 (encNorth p).2 = some p := by
  cases p with
  | lo p s n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decPS_div p s natRadix n h, Option.map_some]
    congr 2; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  | ln p s e =>
    simp only [encNorth, decNorth, decPS_div p s 2 e.val e.isLt, Option.map_some, fin2_mul2]
  | bi p s => simp only [encNorth, decNorth, Nat.div_one, decPS_encPS, Option.map_some]
  | cp p s => simp only [encNorth, decNorth, Nat.div_one, decPS_encPS, Option.map_some]
  | branch p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))),
      Option.map_some, n2b_mul2]
  | q p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))),
      Option.map_some, n2b_mul2]
  | d p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))),
      Option.map_some, n2b_mul2]
  | sa p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))),
      Option.map_some, n2b_mul2]
  | store tr e =>
    simp only [encNorth, decNorth, decTr_div tr 3 (encStoreEdge e) (by cases e <;> decide),
      Option.map_some, decStoreEdge_enc]
  | northPath tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  | evenJog tr e => simp only [encNorth, decNorth, decTr_div tr 2 e.val e.isLt, Option.map_some,
      fin2_mul2]
  | evenDrop tr e => simp only [encNorth, decNorth, decTr_div tr 2 e.val e.isLt, Option.map_some,
      fin2_mul2]
  | oddRepair tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  | returnPath tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
  | bridge tr k o =>
    have hk := k.isLt
    have ho := b2n_le o
    have h4 : ((encTr tr * 2 + k.val) * 2 + b2n o) / 4 = encTr tr := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    have h2 : ((encTr tr * 2 + k.val) * 2 + b2n o) / 2 = encTr tr * 2 + k.val := by ((((try simp only [stateRadix, natRadix] at *) <;> omega)))
    simp only [encNorth, decNorth, h4, h2, decTr_encTr, Option.map_some, fin2_mul2, n2b_mul2]

theorem decPort_encPort (port : GuidePort) : decPort (encPort port) = port := by
  cases port with
  | entrance => rfl
  | edge i =>
    simp [decPort, encPort, i.isLt]
  | fork => rfl

theorem decKey_encKey (k : ResetKey) : decKey (encKey k) = some k := by
  cases k with
  | continueKey => rfl
  | terminalKey => rfl
  | dormant s =>
    have h2 : encP s + 2 - 2 = encP s := by omega
    simp [decKey, encKey, h2, decP_encP]

/-- **The codec law**: `dec` inverts `enc` on small labels. -/
theorem dec_enc (l : Label) (h : small l = true) : dec (enc l) = some l := by
  cases l with
  | north port =>
    have htag : (encNorth port).1 < 15 := by cases port <;> simp [encNorth]
    have h1 : ((encNorth port).1 + 32 * (encNorth port).2) % 32 = (encNorth port).1 := by omega
    have h2 : ((encNorth port).1 + 32 * (encNorth port).2) / 32 = (encNorth port).2 := by omega
    unfold dec
    simp only [enc, h1, h2]
    rw [if_pos htag, decNorth_encNorth port (by simpa [small] using h)]
    rfl
  | guide p t port =>
    have hp : encPort port < 64 := by
      cases port with
      | entrance => decide
      | edge i => have := i.isLt; simp only [encPort]; omega
      | fork => decide
    have h1 : (17 + 32 * (encPS p t * 64 + encPort port)) % 32 = 17 := by omega
    have h2 : (17 + 32 * (encPS p t * 64 + encPort port)) / 32 = encPS p t * 64 + encPort port := by
        omega
    have h3 : (encPS p t * 64 + encPort port) % 64 = encPort port := by omega
    unfold dec
    simp only [enc, h1, h2]
    simp [decPS_div p t 64 _ hp, h3, decPort_encPort]
  | resetStart p key =>
    have hb := b2n_le p
    have h1 : (18 + 32 * (encKey key * 2 + b2n p)) % 32 = 18 := by omega
    have h2 : (18 + 32 * (encKey key * 2 + b2n p)) / 32 = encKey key * 2 + b2n p := by omega
    have h3 : (encKey key * 2 + b2n p) / 2 = encKey key := by omega
    unfold dec
    simp only [enc, h1, h2]
    simp [h3, decKey_encKey, n2b_mul2]

end Tile.Construction.Prefix.StockProbeLabels



end

-- source: Tile.Construction.Prefix.StockOwners
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StockStates

theorem mem_storeBridgeRows {s : State} {b : Bool} {i : Nat} {q : Position 3}
    {t : PhysicalTile 3 Label} (hi : (rawStorePiece true s b)[i]? = some (q, t))
    (hq : q = pos (storeX true) (sourceStoreY (step s b).1 - 1) 2 ∨
      q = pos (storeX true) (sourceStoreY (step s b).1) 2) :
    Row.store s b i ∈ storeBridgeRows s b := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hlt, ?_⟩)
  simp only [hi]
  rw [if_pos hq]

theorem mem_retBridgeRows {s : State} {b : Bool} {i : Nat}
    (hi : i < (Tile.Construction.Prefix.NativeReturn.returnPoints true (step s b).1).length)
    (hc : crossesDown true (step s b).1 ⟨i, hi⟩ = true ∨ crossesIn true (step s b).1 ⟨i, hi⟩ =
        true) :
    Row.ret s b i ∈ retBridgeRows s b := by
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)
  rw [dif_pos hi, if_pos (by rcases hc with hc | hc <;> simp [hc])]

theorem mem_transitions (s : State) (b : Bool) : (s, b) ∈ transitions := by
  unfold transitions
  refine List.mem_flatMap.mpr ⟨s, mem_allStates s, ?_⟩
  cases b <;> simp

theorem mem_preds (s : State) (b : Bool) : (s, b) ∈ preds (step s b).2 := by
  unfold preds
  exact List.mem_filter.mpr ⟨mem_transitions s b, by simp⟩

theorem rawTile_cand_pre (s : State) (b : Bool) (r : Fin 5) {e : Direction 3} {l : Label}
    (h : rawTile true s b (preRole r) e = some l) : Row.pre s r ∈ cand l := by
  unfold preRole at h
  split_ifs at h <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;> ((
                                                                                     first
                                                                                         | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                                         | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                                            (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))

theorem rawTile_cand_branch (s : State) (b : Bool) (r : Fin 3) {e : Direction 3} {l : Label}
    (h : rawTile true s b (branchRole r) e = some l) : Row.branch s b r ∈ cand l := by
  unfold branchRole at h
  split_ifs at h <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;> ((
                                                                                     first
                                                                                         | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                                         | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                                            (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))

/-- A reader face is a raw face, possibly wrapped by `downDown` (same candidates). -/
theorem readerTile_raw {s : State} {b : Bool} {role : Role} {e : Direction 3} {l : Label}
    (h : readerTile true s b role e = some l) :
    ∃ l', rawTile true s b role e = some l' ∧ cand l = cand l' := by
  unfold readerTile at h
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false] at h
  split_ifs at h
  · cases hr : rawTile true s b role e with
    | none => simp [hr] at h
    | some l' =>
      rw [hr] at h
      cases h
      exact ⟨l', rfl, rfl⟩
  · exact ⟨l, h, rfl⟩

theorem pre_cand (s : State) (r : Fin 5) (e : Direction 3) (l : Label)
    (h : tile (.pre s r) e = some l) : Row.pre s r ∈ cand l := by
  obtain ⟨l', h', hc⟩ := readerTile_raw h
  rw [hc]; exact rawTile_cand_pre s false r h'

theorem branch_cand (s : State) (b : Bool) (r : Fin 3) (e : Direction 3) (l : Label)
    (h : tile (.branch s b r) e = some l) : Row.branch s b r ∈ cand l := by
  obtain ⟨l', h', hc⟩ := readerTile_raw h
  rw [hc]; exact rawTile_cand_branch s b r h'

/-- `wrapNative` keeps candidates. -/
theorem wrapNative_raw {s : State} {t : PhysicalTile 3 Label} {e : Direction 3} {l : Label}
    (h : wrapNative s t e = some l) : ∃ l', t e = some l' ∧ cand l = cand l' := by
  unfold wrapNative at h
  split_ifs at h
  · beta_reduce at h
    cases ht : t e with
    | none => simp [ht] at h
    | some l' => rw [ht] at h; cases h; exact ⟨l', rfl, rfl⟩
  · exact ⟨l, h, rfl⟩

theorem double_cand (s : State) (b : Bool) (i : Fin 30) (e : Direction 3) (l : Label)
    (h : tile (.double s b i) e = some l) : Row.double s b i ∈ cand l := by
  have hi := i.isLt
  simp only [tile, doubleTile] at h
  split_ifs at h <;> cases h
  · unfold doubleIncoming; split_ifs <;> ((
                                             first
                                                 | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                 | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                    (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  · unfold doubleOutgoing; split_ifs <;> ((
                                             first
                                                 | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                 | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                    (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))

theorem marker_cand (t : State) (i : Fin 90) (e : Direction 3) (l : Label)
    (h : tile (.marker t i) e = some l) : Row.marker t i ∈ cand l := by
  have hi := i.isLt
  simp only [tile, markerTile] at h
  split_ifs at h <;> cases h
  · unfold markerIncoming; split_ifs with h0
    · ((
          first
              | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
              | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                 (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
    · simp only [cand]; rw [dif_pos (by omega)]; ((
                                                     first
                                                         | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                         | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                            (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  · unfold markerOutgoing; split_ifs with h0
    · simp only [cand]; rw [dif_pos h0]; ((
                                             first
                                                 | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                 | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                    (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
    · ((
          first
              | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
              | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                 (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))

theorem backwrite_cand (i : Fin 534) (e : Direction 3) (l : Label)
    (h : tile (.backwrite i) e = some l) : Row.backwrite i ∈ cand l := by
  have hi := i.isLt
  simp only [tile, Tile.Construction.Prefix.Backwrite.backwriteTile] at h
  split_ifs at h <;> cases h
  · unfold Tile.Construction.Prefix.Backwrite.incoming; split_ifs <;> ((
                                                                          first
                                                                              | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                              | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                                 (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  · unfold Tile.Construction.Prefix.Backwrite.outgoing; split_ifs <;> ((
                                                                          first
                                                                              | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                              | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                                 (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))

theorem guide_cand (t : State) (i : Fin 62) (e : Direction 3) (l : Label)
    (h : tile (.guide t i) e = some l) : Row.guide t i ∈ cand l := by
  have hi := i.isLt
  simp only [tile, Tile.Construction.Prefix.Guide.guideTile] at h
  split_ifs at h <;> cases h
  · unfold Tile.Construction.Prefix.Guide.incoming; split_ifs <;> ((
                                                                      first
                                                                          | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                          | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                             (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  · unfold Tile.Construction.Prefix.Guide.outgoing; split_ifs <;> ((
                                                                      first
                                                                          | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                          | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                             (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))

theorem guide0_cand_of (t : State) (c : Fin 3) (row : Row) {e : Direction 3} {l : Label}
    (h : guide0Tile t c e = some l)
    (hent : row ∈ cand (.guide true t .entrance))
    (hedge : row ∈ cand (.guide true t (.edge 0)))
    (hres : c.val = 2 → row ∈ cand .backwriteResume) : row ∈ cand l := by
  simp only [guide0Tile, Tile.Construction.Prefix.Guide.guideTile,
      Tile.Construction.Prefix.Guide.incoming,
    Tile.Construction.Prefix.Guide.outgoing] at h
  split_ifs at h <;> cases h <;>
    first | exact hent | exact hedge | exact hres (by omega) | (exfalso; omega)

theorem guide0_cand (t : State) (tail : Bool) (e : Direction 3) (l : Label)
    (h : tile (.guide0 t tail) e = some l) : Row.guide0 t tail ∈ cand l := by
  simp only [tile] at h
  refine guide0_cand_of t _ _ h ?_ ?_ ?_
  · cases tail <;> simp [cand, candGuide]
  · cases tail <;> simp [cand, candGuide]
  · cases tail <;> simp

theorem guide0Trig_cand (e : Direction 3) (l : Label)
    (h : tile .guide0Trig e = some l) : Row.guide0Trig ∈ cand l := by
  simp only [tile] at h
  exact guide0_cand_of _ _ _ h (by simp [cand, candGuide]) (by simp [cand, candGuide])
    (fun _ => by simp [cand])

theorem loOriginal_cand (t : State) (c : Fin 3) (row : Row) {e : Direction 3} {l : Label}
    (h : loOriginal t c e = some l)
    (hlo : ∀ n, row ∈ cand (.north (.lo true t n))) : row ∈ cand l := by
  unfold loOriginal at h
  split_ifs at h
  · beta_reduce at h
    cases hr : loRaw t e with
    | none => simp [hr] at h
    | some l' =>
      rw [hr] at h
      cases h
      simp only [loRaw, tile2] at hr
      split_ifs at hr <;> cases hr <;> exact hlo _
  · simp only [loRaw, tile2] at h
    split_ifs at h <;> cases h <;> exact hlo _

theorem loTile_cand_of (t : State) (c : Fin 3) (row : Row) {e : Direction 3} {l : Label}
    (h : loTile t c e = some l)
    (hlo : ∀ n, row ∈ cand (.north (.lo true t n)))
    (hent : c.val = 0 → row ∈ cand (.guide true t .entrance))
    (hmark : c.val = 1 → row ∈ cand (.markIn true t))
    (hbw : c.val = 2 → row ∈ cand .backwriteIn) : row ∈ cand l := by
  simp only [loTile] at h
  split_ifs at h <;>
    first
    | (cases h; first | exact hent (by omega) | exact hmark (by omega) | exact hbw (by omega))
    | cases h
    | exact loOriginal_cand t c row h hlo

theorem lo_cand (t : State) (tail : Bool) (e : Direction 3) (l : Label)
    (h : tile (.lo t tail) e = some l) : Row.lo t tail ∈ cand l := by
  simp only [tile] at h
  refine loTile_cand_of t _ _ h (fun n => ?_) (fun _ => ?_) (fun _ => ?_) (fun hc => ?_)
  · cases tail <;> simp [cand, candNorth]
  · cases tail <;> simp_all [cand, candGuide]
  · cases tail <;> simp_all [cand]
  · cases tail <;> simp at hc

theorem loTrig_cand (e : Direction 3) (l : Label)
    (h : tile .loTrig e = some l) : Row.loTrig ∈ cand l := by
  simp only [tile] at h
  refine loTile_cand_of _ _ _ h (fun n => ?_) (fun hc => ?_) (fun hc => ?_) (fun _ => ?_)
  · simp [cand, candNorth]
  · simp at hc
  · simp at hc
  · simp [cand]

theorem fork_cand (t : State) (e : Direction 3) (l : Label)
    (h : tile (.fork t) e = some l) : Row.fork t ∈ cand l := by
  simp only [tile, forkTileOf] at h
  split_ifs at h <;> cases h
  · simp [cand, candGuide]
  · simp [cand, candNorth]
  · simp only [cand, resetKey]; split_ifs with hd
    · subst hd; simp [keyState]
    · simp [keyState]

theorem storeLen_eq (s : State) (b : Bool) :
    storeLen s b = northRunCount b (step s b).1 + 10 := by
  simp [storeLen, rawStorePiece, oddTerminal]

/-- The tiles of the raw store piece, by index. -/
theorem rawStore_cand (s : State) (b : Bool) (i : Nat) (q : Position 3) (t : PhysicalTile 3 Label)
    (hi : (rawStorePiece true s b)[i]? = some (q, t)) {e : Direction 3} {l : Label}
    (h : t e = some l) : Row.store s b i ∈ cand l := by
  have hk := storeLen_eq s b
  simp only [rawStorePiece, if_true, List.cons_append, List.nil_append] at hi
  match i, hi with
  | 0, hi =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [startTile, if_true, tile2] at h
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  | 1, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [startSecondTile, tile2] at h
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  | 2, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [bridgeStartTile, tile2] at h
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  | 3, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [northCornerTile, tile2] at h
    split_ifs at h <;> cases h <;> ((
                                       first
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                           | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                              (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
  | j + 4, hi =>
    simp only [List.getElem?_cons_succ] at hi
    by_cases hj : j < northRunCount b (step s b).1
    · rw [List.getElem?_append_left (by simpa using hj)] at hi
      simp at hi
      obtain ⟨a, ha, -, rfl⟩ := hi
      obtain ⟨_, ha⟩ := List.getElem?_eq_some_iff.mp ha
      simp only [List.getElem_finRange] at ha
      subst ha
      simp only [northRunTile, tile2] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                             | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
    · obtain ⟨m, rfl⟩ : ∃ m, j = northRunCount b (step s b).1 + m :=
        ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
      rw [List.getElem?_append_right (by simp)] at hi
      simp [oddTerminal] at hi
      match m, hi with
      | 0, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 1, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 2, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 3, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 4, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | 5, hi =>
        simp at hi; obtain ⟨-, rfl⟩ := hi
        simp only [tile2] at h; split_ifs at h <;> cases h <;> ((
                                                                   first
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                                                                       | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                                                                          (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
      | _ + 6, hi => simp at hi

theorem store_mem_storeRows {s : State} {b : Bool} {i : Nat} {q : Position 3}
    {t : PhysicalTile 3 Label} (hi : (rawStorePiece true s b)[i]? = some (q, t)) :
    Row.store s b i ∈ storeRows s b := by
  have := (List.getElem?_eq_some_iff.mp hi).1
  simp [storeRows, storeLen]
  omega

theorem store_cand (s : State) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.store s b i) e = some l) : Row.store s b i ∈ cand l := by
  simp only [tile, storeTile] at h
  rcases hr : (rawStorePiece true s b)[i]? with _ | ⟨q, t⟩ <;> simp only [hr] at h
  · simp [blank] at h
  · have hmem := store_mem_storeRows hr
    simp only [nativeStoreTile] at h
    split_ifs at h
    · cases h; simp only [cand]; exact List.mem_cons_of_mem _ hmem
    · obtain ⟨l', h', hc⟩ := wrapNative_raw h
      rw [hc]
      simp only [shiftedStoreTile] at h'
      split_ifs at h' with hb1 hb2
      · cases h'; simpa [cand, candNorth, transition] using mem_storeBridgeRows hr (Or.inl hb1.1)
      · cases h'; simpa [cand, candNorth, transition] using mem_storeBridgeRows hr (Or.inr hb2.1)
      · exact rawStore_cand s b i q t hr h'

theorem storeBridge_cand (s : State) (b : Bool) (e : Direction 3) (l : Label)
    (h : tile (.storeBridge s b) e = some l) : Row.storeBridge s b ∈ cand l := by
  simp only [tile, nativeStoreTile] at h
  split_ifs at h
  · cases h; simp [cand, storeRows]
  · obtain ⟨l', h', hc⟩ := wrapNative_raw h
    rw [hc]
    simp only [storeBridge, tile2] at h'
    split_ifs at h' <;> cases h' <;> simp [cand, candNorth, storeBridgeRows, transition]

theorem ret_cand (s : State) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.ret s b i) e = some l) : Row.ret s b i ∈ cand l := by
  simp only [tile, retTile] at h
  split_ifs at h with hi
  · have hmem : Row.ret s b i ∈ retRows s b := by simp [retRows, retLen]; omega
    simp only [nativeReturnTile] at h
    split_ifs at h
    · cases h; simp only [cand]; exact List.mem_cons_of_mem _ hmem
    · obtain ⟨l', h', hc⟩ := wrapNative_raw h
      rw [hc]
      simp only [shiftedReturnTile] at h'
      split_ifs at h' with hc1 hc2
      · cases h'; simpa [cand, candNorth, transition] using mem_retBridgeRows hi (Or.inl hc1.1)
      · cases h'; simpa [cand, candNorth, transition] using mem_retBridgeRows hi (Or.inr hc2.1)
      · simp only [Tile.Construction.Prefix.NativeReturn.returnTile] at h'
        split_ifs at h' with h5 h6 h7 <;> cases h'
        · ((
              first
                  | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                  | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                     (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
        · ((
              first
                  | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition]; done)
                  | (simp [cand, candNorth, candGuide, storeRows, retRows, keyState, transition] <;>
                     (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega)))
        · simp only [cand, candNorth, List.mem_append, List.mem_map]
          right
          exact ⟨(s, b), mem_preds s b, by simp [retLen]; omega⟩
  · simp [blank] at h

theorem retBridge_cand (s : State) (b : Bool) (e : Direction 3) (l : Label)
    (h : tile (.retBridge s b) e = some l) : Row.retBridge s b ∈ cand l := by
  simp only [tile, nativeReturnTile] at h
  split_ifs at h
  · cases h; simp [cand, retRows]
  · obtain ⟨l', h', hc⟩ := wrapNative_raw h
    rw [hc]
    simp only [returnBridge, tile2] at h'
    split_ifs at h' <;> cases h' <;> simp [cand, candNorth, retBridgeRows, transition]

/-- **The owner law**: every row carrying a label on some face is a candidate of that label. -/
theorem tile_cand (r : Row) (e : Direction 3) (l : Label) (h : tile r e = some l) : r ∈ cand l := by
  cases r with
  | pre s i => exact pre_cand s i e l h
  | branch s b i => exact branch_cand s b i e l h
  | store s b i => exact store_cand s b i e l h
  | storeBridge s b => exact storeBridge_cand s b e l h
  | double s b i => exact double_cand s b i e l h
  | ret s b i => exact ret_cand s b i e l h
  | retBridge s b => exact retBridge_cand s b e l h
  | lo t tail => exact lo_cand t tail e l h
  | loTrig => exact loTrig_cand e l h
  | marker t i => exact marker_cand t i e l h
  | backwrite i => exact backwrite_cand i e l h
  | guide0 t tail => exact guide0_cand t tail e l h
  | guide0Trig => exact guide0Trig_cand e l h
  | guide t i => exact guide_cand t i e l h
  | fork t => exact fork_cand t e l h

theorem cand_eq (l : Label) : cand l = candCore l ++ predsPart l := by
  induction l with
  | north port => cases port <;> first | rfl | exact (List.append_nil _).symm
  | downDown l ih => exact ih
  | _ => exact (List.append_nil _).symm

theorem predsPart_ret {l : Label} {r : Row} (h : r ∈ predsPart l) :
    ∃ s b, r = .ret s b (retLen s b - 1) := by
  induction l with
  | north port =>
    cases port <;> simp only [predsPart, predsNorth, List.not_mem_nil] at h
    obtain ⟨sb, -, rfl⟩ := List.mem_map.mp h
    exact ⟨sb.1, sb.2, rfl⟩
  | downDown l ih => exact ih h
  | _ => simp [predsPart] at h

/-- The last return tile meets the LO tail on face `xp`. -/
theorem lastFace (w : Bool) (i : Fin (Tile.Construction.Prefix.NativeReturn.returnPoints true
    w).length)
    (h : ¬ i.val + 1 < (Tile.Construction.Prefix.NativeReturn.returnPoints true w).length) :
    Tile.Construction.Prefix.NativeReturn.toward (Tile.Construction.Prefix.NativeReturn.returnPoint
        true w i)
      (Tile.Construction.Prefix.NativeReturn.successor true w i) = xp := by
  revert i h
  cases w <;> decide

theorem wrapNative_preds {s : State} {t : PhysicalTile 3 Label} {e : Direction 3} {l : Label}
    (h : wrapNative s t e = some l) : ∃ l', t e = some l' ∧ predsPart l = predsPart l' := by
  unfold wrapNative at h
  split_ifs at h
  · beta_reduce at h
    cases ht : t e with
    | none => simp [ht] at h
    | some l' => rw [ht] at h; cases h; exact ⟨l', rfl, rfl⟩
  · exact ⟨l, h, rfl⟩

/-- A return row carrying a label with predecessor rows carries it on face `xp`. -/
theorem ret_face_xp (s : State) (b : Bool) (i : Nat) (e : Direction 3) (l : Label)
    (h : tile (.ret s b i) e = some l) (hp : predsPart l ≠ []) : e = xp := by
  simp only [tile, retTile] at h
  split_ifs at h with hi
  · simp only [nativeReturnTile] at h
    split_ifs at h
    · cases h; exact (hp rfl).elim
    · obtain ⟨l', h', hc⟩ := wrapNative_preds h
      rw [hc] at hp
      simp only [shiftedReturnTile] at h'
      split_ifs at h' with hc1 hc2
      · cases h'; exact (hp rfl).elim
      · cases h'; exact (hp rfl).elim
      · simp only [Tile.Construction.Prefix.NativeReturn.returnTile] at h'
        split_ifs at h' with h5 h6 h7 <;> cases h'
        · exact (hp rfl).elim
        · exact (hp rfl).elim
        · subst h6; exact lastFace _ _ h7
  · simp [blank] at h

/-- **The owner law by face**: a row carrying `l` on face `e` is a core candidate of `l`, or one of
its predecessor return rows and then `e = xp`. -/
theorem tile_cand_face (r : Row) (e : Direction 3) (l : Label) (h : tile r e = some l) :
    r ∈ candCore l ∨ (e = xp ∧ r ∈ predsPart l) := by
  have hc := tile_cand r e l h
  rw [cand_eq, List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inl hc
  · obtain ⟨s, b, rfl⟩ := predsPart_ret hc
    exact Or.inr ⟨ret_face_xp s b _ e l h (List.ne_nil_of_mem hc), hc⟩

end Tile.Construction.Prefix.StockStation



end

-- source: Tile.Construction.Prefix.StockTailDrop
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockTail

theorem phOf_phIdx (ph : Tile.Construction.Prefix.ProbeResetLN.Phase) : phOf (phIdx ph) = ph := by
  cases ph <;> rfl

theorem phIdx_lt (ph : Tile.Construction.Prefix.ProbeResetLN.Phase) : phIdx ph < 6 := by
  cases ph <;> decide

theorem decR_encR (p : Tile.Construction.Prefix.ProbeResetLN.Port) : decR (encR p) = some p := by
  cases p with
  | edge p ph i =>
    have hl := phIdx_lt ph
    have h3 : (6 * i + phIdx ph) % 6 = phIdx ph := by omega
    have h4 : (6 * i + phIdx ph) / 6 = i := by omega
    cases p
    · have h1 : 32 * (6 * i + phIdx ph) % 32 = 0 := by omega
      have h2 : 32 * (6 * i + phIdx ph) / 32 = 6 * i + phIdx ph := by omega
      simp [decR, encR, h1, h2, h3, h4, phOf_phIdx]
    · have h1 : (32 * (6 * i + phIdx ph) + 1) % 32 = 1 := by omega
      have h2 : (32 * (6 * i + phIdx ph) + 1) / 32 = 6 * i + phIdx ph := by omega
      simp [decR, encR, h1, h2, h3, h4, phOf_phIdx]
  | lower p first => cases p <;> cases first <;> rfl
  | r2 => rfl
  | continueIn p => cases p <;> rfl
  | terminalIn p => cases p <;> rfl
  | tailFork p => cases p <;> rfl
  | westIn p => cases p <;> rfl
  | arrive p => cases p <;> rfl
  | upper p => cases p <;> rfl
  | launch p => cases p <;> rfl

end Tile.Construction.Prefix.StockTail

namespace Tile.Construction.Prefix.StockTailDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem decB_encB (g : DBase) (h : smallB g = true) : decB (encB g) = some g := by
  cases g with
  | st l =>
    have h1 : 4 * Tile.Construction.Prefix.StockProbeLabels.enc l % 4 = 0 := by omega
    have h2 : 4 * Tile.Construction.Prefix.StockProbeLabels.enc l / 4 =
        Tile.Construction.Prefix.StockProbeLabels.enc l := by omega
    simp [decB, encB, h1, h2, Tile.Construction.Prefix.StockProbeLabels.dec_enc l h]
  | rs p =>
    have h1 : (4 * Tile.Construction.Prefix.StockTail.encR p + 1) % 4 = 1 := by omega
    have h2 : (4 * Tile.Construction.Prefix.StockTail.encR p + 1) / 4 =
        Tile.Construction.Prefix.StockTail.encR p := by omega
    simp [decB, encB, h1, h2, Tile.Construction.Prefix.StockTail.decR_encR]
  | start => rfl

theorem decD_encD (l : DLab) (h : smallD l = true) : decD (encD l) = some l := by
  cases l with
  | base g =>
    have h1 : 4 * encB g % 4 = 0 := by omega
    have h2 : 4 * encB g / 4 = encB g := by omega
    simp [decD, encD, h1, h2, decB_encB g h]
  | dz g k =>
    simp only [smallD, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (4 * (8 * encB g + k) + 1) % 4 = 1 := by omega
    have h2 : (4 * (8 * encB g + k) + 1) / 4 / 8 = encB g := by omega
    have h3 : (4 * (8 * encB g + k) + 1) / 4 % 8 = k := by omega
    simp [decD, encD, h1, h2, h3, decB_encB g h.1]
  | launch => rfl

end Tile.Construction.Prefix.StockTailDrop



end

-- source: Tile.Construction.Prefix.StockTailRule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockTail

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section Work

end Work

theorem decRet_encRet (p : Tile.Construction.Prefix.Return.Port) : decRet (encRet p) = some p := by
  cases p with
  | entrance i =>
    have h1 : 8 * i % 8 = 0 := by omega
    have h2 : 8 * i / 8 = i := by omega
    simp [decRet, encRet, h1, h2]
  | middle i =>
    have h1 : (8 * i + 1) % 8 = 1 := by omega
    have h2 : (8 * i + 1) / 8 = i := by omega
    simp [decRet, encRet, h1, h2]
  | terminal i =>
    have h1 : (8 * i + 2) % 8 = 2 := by omega
    have h2 : (8 * i + 2) / 8 = i := by omega
    simp [decRet, encRet, h1, h2]
  | _ => rfl

theorem sealOf_sealIdx (ph : Tile.Construction.Prefix.SealLN.Phase) : sealOf (sealIdx ph) = ph := by
  cases ph <;> rfl

theorem sealIdx_lt (ph : Tile.Construction.Prefix.SealLN.Phase) : sealIdx ph < 3 := by
  cases ph <;> decide

theorem decSeal_encSeal (p : Tile.Construction.Prefix.SealLN.Port) : decSeal (encSeal p) =
    some p := by
  cases p with
  | edge ph i =>
    have hl := sealIdx_lt ph
    have h1 : 8 * (3 * i + sealIdx ph) % 8 = 0 := by omega
    have h2 : 8 * (3 * i + sealIdx ph) / 8 = 3 * i + sealIdx ph := by omega
    have h3 : (3 * i + sealIdx ph) % 3 = sealIdx ph := by omega
    have h4 : (3 * i + sealIdx ph) / 3 = i := by omega
    simp [decSeal, encSeal, h1, h2, h3, h4, sealOf_sealIdx]
  | _ => rfl

end Tile.Construction.Prefix.StockTail



end

-- source: Tile.Construction.Prefix.StockTail
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockTail

open Tile.Geometry Tile.Checker Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem mem_dirs (q : Direction 3) : q ∈ dirs := by
  obtain ⟨a, s⟩ := q
  fin_cases a <;> cases s <;> decide

theorem ownerCheck_eq : ownerCheck = true := by decide +kernel

/-- **The tail owner law**: a tail row carrying `l` is listed among the owners of `l`. -/
theorem tail_owner_law (i : Nat) (hi : i < count) (q : Direction 3) (l : GLab)
    (h : face i q = some l) : i ∈ owners l := by
  have h1 := List.all_eq_true.mp ownerCheck_eq i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 q (mem_dirs q)
  rw [h] at h2
  simpa using h2

end Tile.Construction.Prefix.StockTail



end

-- source: Tile.Construction.Prefix.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Stock

open Tile.Geometry Tile.Checker Tile.Checker.IndexTree Tile.Checker.TreeStock

open Tile.Construction.Prefix.StockTail

section Q6

open Tile.Construction.Prefix.StockStation Tile.Construction.Prefix.StockStates

open Tile.Construction.Prefix.Transition

theorem q6Blocks_ok : (KTree.toList Tile.Construction.Prefix.StockLayout.q6Blocks).all
    (fun e => q6BlockOK e.1 e.2) = true := by
  decide +kernel

theorem classList_fin : ∀ mask < 8, ∀ j < 3, ∀ c : Fin 3,
    (classList mask)[j]? = some c → (classList mask).idxOf c = j := by decide

theorem classList_len : ∀ mask < 8, (classList mask).length ≤ 3 := by decide

theorem classList_idx {mask j : Nat} {c : Fin 3} (hm : mask < 8)
    (h : (classList mask)[j]? = some c) :
    (classList mask).idxOf c = j := by
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp h
  exact classList_fin mask hm j (by have := classList_len mask hm; omega) c h

theorem classList_two {mask j : Nat} {c : Fin 3} (h : (classList mask)[j]? = some c)
    (hc : c.val = 2) :
    mask / 4 % 2 = 1 := by
  have hm : c ∈ classList mask := List.mem_of_getElem? h
  simp only [classList, List.mem_filter] at hm
  have := hm.2
  rw [hc] at this
  simpa using this

theorem tailFin (c : Fin 3) (h : ¬ c.val = 2) : (if (c.val == 1) = true then (1 : Fin 3) else 0) =
    c := by
  fin_cases c <;> simp_all

theorem bitN_key (k : Nat) : k / 2 * 2 + bitN (k % 2 == 1) = k := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [bitN, h] <;> omega

theorem q6Idx_eq {r : Row} {st m : Nat} (hm : m < 8)
    (hf : Tile.Construction.Prefix.StockLayout.q6Starts.find
        ((q6Block r).1 * 10000 + (q6Block r).2) = some (st * 8 + m)) :
    q6Idx r = st + q6Local m r := by
  unfold q6Idx
  rw [hf]
  dsimp only
  rw [show (st * 8 + m) / 8 = st by omega, show (st * 8 + m) % 8 = m by omega]

theorem dblLen_cases (s : Tile.Construction.Prefix.State.State) : dblLen s = 30 ∨ dblLen s = 0 := by
  unfold dblLen; split <;> simp

theorem lo_local (mask : Nat) (t : Tile.Construction.Prefix.State.State) (c : Fin 3) :
    q6Local mask (loOf t c) = (classList mask).idxOf c := by
  unfold loOf
  split_ifs with h
  · have : c = 2 := Fin.ext h
    subst this; rfl
  · simp only [q6Local]; rw [tailFin c h]

theorem guide0_local (mask : Nat) (t : Tile.Construction.Prefix.State.State) (c : Fin 3) :
    q6Local mask (guide0Of t c) = (classList mask).length + (classList mask).idxOf c := by
  unfold guide0Of
  split_ifs with h
  · have : c = 2 := Fin.ext h
    subst this; rfl
  · simp only [q6Local]; rw [tailFin c h]

theorem lo_block (t : Tile.Construction.Prefix.State.State) (c : Fin 3)
    (hc : c.val = 2 → t = triggerNext) :
    q6Block (loOf t c) = (2, encS t) := by
  unfold loOf; split_ifs with h
  · rw [hc h]; rfl
  · rfl

theorem guide0_block (t : Tile.Construction.Prefix.State.State) (c : Fin 3)
    (hc : c.val = 2 → t = triggerNext) :
    q6Block (guide0Of t c) = (2, encS t) := by
  unfold guide0Of; split_ifs with h
  · rw [hc h]; rfl
  · rfl

/-- **Layout law.** The row the block layout gives at number `i` has row number `i`. -/
theorem q6Idx_q6At {i : Nat} {r : Row} (h : q6At i = some r) : q6Idx r = i := by
  unfold q6At at h
  cases hf : Tile.Construction.Prefix.StockLayout.q6Blocks.floor i with
  | none => rw [hf] at h; cases h
  | some e =>
    obtain ⟨st, v⟩ := e
    obtain ⟨hmem, hle⟩ := KTree.floor_mem hf
    have hB := List.all_eq_true.mp q6Blocks_ok _ hmem
    simp only [q6BlockOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hB
    obtain ⟨⟨hfind, h3⟩, h2⟩ := hB
    have key : ∀ r : Row, q6Block r = (v % 4, v / 32) → q6Idx r = st + q6Local (v / 4 % 8) r :=
      fun r hr => q6Idx_eq (by omega) (by rw [hr]; exact hfind)
    simp only at hle
    rw [hf] at h
    dsimp only at h
    clear hfind hmem hf
    by_cases hk0 : v % 4 = 0
    · rw [if_pos hk0] at h
      -- pre block
      cases hs : decS (v / 32) with
      | none => rw [hs] at h; cases h
      | some s =>
        rw [hs] at h
        simp only [Option.bind] at h
        have he := encS_of_decS _ _ hs
        clear h2 h3
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          rw [key]
          · simp only [q6Local]; omega
          · simp only [q6Block, hk0, he]
        · cases h
    rw [if_neg hk0] at h
    by_cases hk1 : v % 4 = 1
    · rw [if_pos hk1] at h
      -- station block
      cases hs : decS (v / 32 / 2) with
      | none => rw [hs] at h; cases h
      | some s =>
        rw [hs] at h
        simp only [Option.bind] at h
        have kb : ∀ r : Row, q6Block r = (1, encS s * 2 + bitN (v / 32 % 2 == 1)) →
            q6Idx r = st + q6Local (v / 4 % 8) r := fun r hr => key r (by
              rw [hr, encS_of_decS _ _ hs, bitN_key, hk1])
        have hd := dblLen_cases s
        clear h2 h3 key
        split_ifs at h <;> first
          | (cases h; done)
          | (simp only [Option.some.injEq] at h; subst h; rw [kb]; simp only [q6Local]; omega; rfl)
    rw [if_neg hk1] at h
    by_cases hk2 : v % 4 = 2
    · rw [if_pos hk2] at h
      -- successor block
      cases hs : decS (v / 32) with
      | none => rw [hs] at h; cases h
      | some t =>
        rw [hs] at h
        simp only [Option.bind] at h
        have he := encS_of_decS _ _ hs
        have htrig : ∀ {j : Nat} {c : Fin 3}, (classList (v / 4 % 8))[j]? = some c → c.val = 2 →
            t = triggerNext := by
          intro j c hc h2c
          have hm2 := classList_two hc h2c
          have hk : v / 32 = trigKey :=
            h2.elim (fun h => h.elim (fun h => absurd hk2 h) (fun h =>
                absurd (h.symm.trans hm2) (by decide)))
              id
          have := decS_encS triggerNext
          rw [show encS triggerNext = trigKey from rfl, ← hk, hs] at this
          exact Option.some.inj this
        have kt : ∀ r : Row, q6Block r = (2, encS t) → q6Idx r = st + q6Local (v / 4 % 8) r :=
          fun r hr => key r (by rw [hr, he, hk2])
        clear h2 h3 key
        by_cases hc1 : (classList (v / 4 % 8)).contains 1 = true <;>
          simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h <;>
          split_ifs at h <;> first
          | (cases h; done)
          | (obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
             rw [kt _ (lo_block t c (htrig hc)), lo_local, classList_idx (by omega) hc]
             omega)
          | (obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
             rw [kt _ (guide0_block t c (htrig hc)), guide0_local, classList_idx (by omega) hc]
             omega)
          | (simp only [Option.some.injEq] at h; subst h; rw [kt]
             simp only [q6Local, hc1, Bool.false_eq_true, ↓reduceIte]
             omega; rfl)
    · rw [if_neg hk2] at h
      -- backwrite block
      have hk : v / 32 = 0 := by rcases h3 with h3 | h3 <;> omega
      have hk3 : v % 4 = 3 := by omega
      clear h2 h3
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        rw [key]
        · simp only [q6Local]; omega
        · simp only [q6Block, hk, hk3]
      · cases h

end Q6

section Probe

open Tile.Construction.Prefix.StockProbe

theorem encP_of_decP (n : Nat) (s : PState) (h : decP n = some s) : encP s = n := by
  unfold decP at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem prBlocks_ok : (KTree.toList Tile.Construction.Prefix.StockLayout.prBlocks).all
    (fun e => prBlockOK e.1 e.2) = true := by
  decide +kernel

theorem bitN_630 (k : Nat) (hk : k < 1260) : bitN (k / 630 == 1) * 630 + k % 630 = k := by
  have : k / 630 = 0 ∨ k / 630 = 1 := by omega
  rcases this with h | h <;> simp [bitN, h] <;> omega

theorem prIdx_eq {r : Row} {st : Nat}
    (hf : Tile.Construction.Prefix.StockLayout.prStarts.find
        ((prBlock r).1 * 10000 + (prBlock r).2) = some st) :
    prIdx r = st + prLocal r := by
  unfold prIdx
  rw [hf]

theorem prKey_eq (k : Nat) (s : PState) (hs : decP (k % 630) = some s) (hk : k < 1260) :
    prKey (k / 630 == 1) s = k := by
  unfold prKey
  rw [encP_of_decP _ _ hs]
  exact bitN_630 k hk

/-- **Layout law, PROBE6.** -/
theorem prIdx_prAt {i : Nat} {r : Row} (h : prAt i = some r) : prIdx r = i := by
  unfold prAt at h
  cases hf : Tile.Construction.Prefix.StockLayout.prBlocks.floor i with
  | none => rw [hf] at h; cases h
  | some e =>
    obtain ⟨st, v⟩ := e
    obtain ⟨hmem, hle⟩ := KTree.floor_mem hf
    have hB := List.all_eq_true.mp prBlocks_ok _ hmem
    simp only [prBlockOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hB
    obtain ⟨⟨⟨hfind, h3⟩, h1⟩, h0⟩ := hB
    have key : ∀ r : Row, prBlock r = (v % 4, v / 4) → prIdx r = st + prLocal r :=
      fun r hr => prIdx_eq (by rw [hr]; exact hfind)
    simp only at hle
    rw [hf] at h
    dsimp only at h
    clear hfind hmem hf
    by_cases hk0 : v % 4 = 0
    · rw [if_pos hk0] at h
      cases hs : decP (v / 4 % 630) with
      | none => rw [hs] at h; cases h
      | some s =>
        rw [hs] at h
        simp only [Option.bind] at h
        have hpk := prKey_eq (v / 4) s hs (by rcases h0 with h0 | h0 <;> omega)
        clear h0 h1 h3
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          rw [key]
          · simp only [prLocal]; omega
          · simp only [prBlock, hpk, hk0]
        · cases h
    rw [if_neg hk0] at h
    by_cases hk1 : v % 4 = 1
    · rw [if_pos hk1] at h
      cases hs : decP (v / 4 / 2 % 630) with
      | none => rw [hs] at h; cases h
      | some s =>
        rw [hs] at h
        simp only [Option.bind] at h
        have hpk := prKey_eq (v / 4 / 2) s hs (by rcases h1 with h1 | h1 <;> omega)
        have kb : ∀ r : Row, prBlock r = (1, prKey (v / 4 / 2 / 630 == 1) s * 2 +
            bitN (v / 4 % 2 == 1)) →
            prIdx r = st + prLocal r := fun r hr => key r (by rw [hr, hpk, bitN_key, hk1])
        clear h0 h1 h3 key
        split_ifs at h <;> first
          | (cases h; done)
          | (simp only [Option.some.injEq] at h; subst h; rw [kb]; simp only [prLocal]; omega; rfl)
    · rw [if_neg hk1] at h
      cases hs : decP (v / 4 % 630) with
      | none => rw [hs] at h; cases h
      | some t =>
        rw [hs] at h
        simp only [Option.bind] at h
        have hk2 : v % 4 = 2 := by omega
        have hpk := prKey_eq (v / 4) t hs (by rcases h0 with h0 | h0 <;> omega)
        have kt : ∀ r : Row, prBlock r = (2, prKey (v / 4 / 630 == 1) t) → prIdx r = st +
            prLocal r :=
          fun r hr => key r (by rw [hr, hpk, hk2])
        clear h0 h1 h3 key
        by_cases hp : (v / 4 / 630 == 1) = true <;>
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at h <;>
          split_ifs at h <;> first
          | (cases h; done)
          | (simp only [Option.some.injEq] at h; subst h; rw [kt]
             · simp only [prLocal, Bool.false_eq_true, ↓reduceIte]; omega
             · simp only [prBlock, hp])

end Probe

theorem tail_code (x t : Nat) (ht : t < 6) :
    (3 * (6 * x + t) + 2) % 3 = 2 ∧ (3 * (6 * x + t) + 2) / 3 % 6 = t ∧ (3 * (6 * x + t) + 2) / 3 /
        6 = x := by
  omega

/-- **The codec law** for the stock's labels. -/
theorem decG_encG (l : GLab) (h : smallG l = true) : decG (encG l) = some l := by
  cases l with
  | q6 l =>
    have h1 : 3 * Tile.Construction.Prefix.StockLabels.enc l % 3 = 0 := by omega
    have h2 : 3 * Tile.Construction.Prefix.StockLabels.enc l / 3 =
        Tile.Construction.Prefix.StockLabels.enc l := by omega
    simp [decG, encG, h1, h2, Tile.Construction.Prefix.StockLabels.dec_enc l h]
  | pr l =>
    have h1 : (3 * Tile.Construction.Prefix.StockProbeLabels.enc l + 1) % 3 = 1 := by omega
    have h2 : (3 * Tile.Construction.Prefix.StockProbeLabels.enc l + 1) / 3 =
        Tile.Construction.Prefix.StockProbeLabels.enc l := by omega
    simp [decG, encG, h1, h2, Tile.Construction.Prefix.StockProbeLabels.dec_enc l h]
  | rst p =>
    obtain ⟨h1, h2, h3⟩ := tail_code (encR p) 0 (by omega)
    simp only [Nat.add_zero] at h1 h2 h3
    simp [decG, encG, h1, h2, h3, decR_encR]
  | work p =>
    obtain ⟨h1, h2, h3⟩ := tail_code (encR p) 1 (by omega)
    simp [decG, encG, h1, h2, h3, decR_encR]
  | ret p =>
    obtain ⟨h1, h2, h3⟩ := tail_code (encRet p) 2 (by omega)
    simp [decG, encG, h1, h2, h3, decRet_encRet]
  | sealP p =>
    obtain ⟨h1, h2, h3⟩ := tail_code (encSeal p) 3 (by omega)
    simp [decG, encG, h1, h2, h3, decSeal_encSeal]
  | drop priv l =>
    obtain ⟨h1, h2, h3⟩ := tail_code (2 * Tile.Construction.Prefix.StockTailDrop.encD l +
        (if priv then 1 else 0)) 4 (by omega)
    have h4 : (2 * Tile.Construction.Prefix.StockTailDrop.encD l + (if priv then 1 else 0)) / 2 =
        Tile.Construction.Prefix.StockTailDrop.encD l := by
      split <;> omega
    have hd := Tile.Construction.Prefix.StockTailDrop.decD_encD l h
    simp only [decG, encG, h1, h2, h3, h4, hd]
    cases priv <;> simp
  | tail k =>
    obtain ⟨h1, h2, h3⟩ := tail_code k 5 (by omega)
    simp [decG, encG, h1, h2, h3]

theorem pinCode_some {l : GLab} {c : Nat} (h : pinCode l = some c) :
    decG (Tile.Construction.Prefix.StockNumbering.labNew c) = some l ∧ c < N := by
  unfold pinCode at h
  split_ifs at h with hs
  obtain ⟨hc, hn⟩ := Tile.Construction.Prefix.StockNumbering.labOld_some h
  exact ⟨by rw [hn]; exact decG_encG l hs, hc⟩

/-- **Owner law of the stock**: a pinned row whose face carries code `c` is listed by `ownersN
c`. -/
theorem owner_law_proof (i : Nat) (hi : i < nR) (q : Direction 3) (c : Nat)
    (h : faceCode i q = some c) : i ∈ ownersN c q := by
  have hc := h
  unfold faceCode at hc
  cases hl : typedFace i q with
  | none => rw [hl] at hc; cases hc
  | some l =>
    rw [hl] at hc
    have hc' : pinCode l = some c := hc
    obtain ⟨hdec, -⟩ := pinCode_some hc'
    have hpin : pinOf i = some i := by
      unfold pinOf
      rw [if_pos hi]
    unfold ownersN
    rw [hdec]
    dsimp only
    rw [if_pos hc', List.mem_append]
    unfold typedFace at hl
    split_ifs at hl with h1 h2
    · -- a Q6SER row
      cases hat : q6At i with
      | none => rw [hat] at hl; cases hl
      | some r =>
        rw [hat] at hl
        simp only at hl
        have hidx := q6Idx_q6At hat
        cases ht : Tile.Construction.Prefix.StockStation.tile r q with
        | none => rw [ht] at hl; cases hl
        | some l' =>
          rw [ht] at hl
          cases hl
          left
          refine List.mem_filterMap.mpr ⟨r, ?_, ?_⟩
          · rcases Tile.Construction.Prefix.StockStation.tile_cand_face r q l' ht with hm | ⟨rfl,
              hm⟩
            · exact List.mem_append_left _ hm
            · exact List.mem_append_right _ (by simpa using hm)
          · rw [if_pos ⟨ht, by rw [hidx]; exact h1, by rw [hidx]; exact hat⟩, hidx]
            exact hpin
    · -- a PROBE6 row
      cases hat : prAt (i - nQ) with
      | none => rw [hat] at hl; cases hl
      | some r =>
        rw [hat] at hl
        simp only at hl
        have hidx := prIdx_prAt hat
        cases ht : Tile.Construction.Prefix.StockProbe.tile r q with
        | none => rw [ht] at hl; cases hl
        | some l' =>
          rw [ht] at hl
          cases hl
          left
          refine List.mem_filterMap.mpr ⟨r, ?_, ?_⟩
          · rcases Tile.Construction.Prefix.StockProbe.tile_cand_face r q l' ht with hm | ⟨rfl, hm⟩
            · exact List.mem_append_left _ hm
            · exact List.mem_append_right _ (by simpa using hm)
          · rw [if_pos ⟨ht, by omega, by rw [hidx]; exact hat⟩,
              show prIdx r + nQ = i by omega]
            exact hpin
    · -- a tail row
      right
      have hnR : nR = nQ + nP + Tile.Construction.Prefix.StockTail.count := rfl
      have hk := Tile.Construction.Prefix.StockTail.tail_owner_law (i - nQ - nP) (by omega) q l hl
      refine List.mem_filterMap.mpr ⟨_, hk, ?_⟩
      rw [if_pos hl, show i - nQ - nP + nQ + nP = i by omega]
      exact hpin

end Tile.Construction.Prefix.Stock



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.Stock in
open Tile.Geometry in
open Tile.Checker in
open Tile.Checker.IndexTree in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.StockTail in
open Tile.Construction.Prefix.StockStation in
open Tile.Construction.Prefix.StockStates in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.StockProbe in
theorem solution :
    ∀ (i : Nat) (hi : i < nR) (q : Direction 3) (c : Nat)
    (h : faceCode i q = some c),
    i ∈ ownersN c q :=
  @Tile.Construction.Prefix.Stock.owner_law_proof
end
