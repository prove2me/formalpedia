-- Prove2me | solution 1 for Lax689794Proofs.Fun.E5C3.applyRun_runs
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:12:36.400071+00:00
-- url     : https://prove2.me/submissions/a9cfc9b6-88a9-4485-bc36-beeea9d8e397

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_cb.hex_e4.Def_BodlaenderKloks_FunctionalMachine
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Theorems.hex_28.hex_00.Thm_Lax689794Proofs_Fun_E1A_typical_runs

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

-- Lax689794Proofs.Seq.Stack
section SourceModule3

/-! ### `Lax689794Proofs.Seq.Basic` -/

section

/-!
# Typical sequences (Bodlaender–Kloks, §3): the two reduction operations

Integer sequences are `List ℕ`.  This file defines the two operations of Def. 3.5
(remove a consecutive repetition; the *typical operation*) as one reduction step `Red`,
its reflexive-transitive closure `Reach`, the normal forms `NF` ("no operation possible
any more"), and an index view (`Dup`, `Win`) of the same notions.
-/

namespace Lax689794Proofs.Seq

theorem InR.right (x y : ℕ) : InR y x y := by unfold InR; omega

/-! ### The index view -/

/-- Entry `i` of `a` (`0` outside the range). -/
def ent (a : List ℕ) (i : ℕ) : ℕ := a.getD i 0

@[simp] theorem ent_cons_zero (x : ℕ) (a : List ℕ) : ent (x :: a) 0 = x := by
  simp [ent]

@[simp] theorem ent_cons_succ (x : ℕ) (a : List ℕ) (i : ℕ) : ent (x :: a) (i + 1) = ent a i := by
  simp [ent]

theorem ent_eq_getElem {a : List ℕ} {i : ℕ} (h : i < a.length) : ent a i = a[i] := by
  unfold ent; exact List.getD_eq_getElem _ _ h

theorem ent_mem {a : List ℕ} {i : ℕ} (h : i < a.length) : ent a i ∈ a := by
  rw [ent_eq_getElem h]; exact List.getElem_mem h

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Seq.Stack` -/

section

/-!
# The stack algorithm computing the typical sequence

`typical a` is a left fold of `push` over `a`; the intermediate state is always a normal
form.  `push t y` cuts the stack back to the *leftmost* index `i` whose entry `t_i` "sees"
the rest of the stack `t_{i+1}, …` inside the interval spanned by `t_i` and the new entry `y`,
and then appends `y`.
-/

namespace Lax689794Proofs.Seq

/-- Index `i` is a *candidate* for the new entry `y`: everything above it lies between `t_i` and
`y`. -/
def Cand (t : List ℕ) (i y : ℕ) : Prop :=
  ∀ k, i < k → k < t.length → InR (ent t k) (ent t i) y

theorem cand_cons_zero {x : ℕ} {t : List ℕ} {y : ℕ} :
    Cand (x :: t) 0 y ↔ ∀ z ∈ t, InR z x y := by
  constructor
  · intro h z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hz
    have := h (u + 1) (by omega) (by simp; omega)
    rw [← ent_eq_getElem hu]; simpa using this
  · intro h k hk hk'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ent_cons_succ, ent_cons_zero]
    exact h _ (ent_mem (by simp at hk'; omega))

theorem cand_cons_succ {x : ℕ} {t : List ℕ} {i y : ℕ} :
    Cand (x :: t) (i + 1) y ↔ Cand t i y := by
  constructor
  · intro h k hk hk'
    have := h (k + 1) (by omega) (by simp; omega)
    simpa using this
  · intro h k hk hk'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ent_cons_succ]
    exact h _ (by omega) (by simp at hk'; omega)

theorem cut_spec {t : List ℕ} {y : ℕ} (h0 : t ≠ []) (hy : t ≠ [y]) :
    ∃ i, i < t.length ∧ Cand t i y ∧ (∀ i' < i, ¬ Cand t i' y) ∧ cut t y = t.take (i + 1) := by
  induction t with
  | nil => exact absurd rfl h0
  | cons x t0 ih =>
    by_cases h : ∀ z ∈ t0, InR z x y
    · have hc : cut (x :: t0) y = [x] := by
        rw [cut, if_pos h, if_neg]
        rintro ⟨h1, h2⟩; subst h1; subst h2; exact hy rfl
      exact ⟨0, by simp, cand_cons_zero.mpr h, fun i' hi' => absurd hi' (by omega), by simp [hc]⟩
    · have hc : cut (x :: t0) y = x :: cut t0 y := by rw [cut, if_neg h]
      have ht0 : t0 ≠ [] := by
        rintro rfl; exact h (by simp)
      have ht0y : t0 ≠ [y] := by
        rintro rfl; exact h (by simp [InR.right])
      obtain ⟨i, hi, hci, hli, hcut⟩ := ih ht0 ht0y
      refine ⟨i + 1, by simp; omega, cand_cons_succ.mpr hci, ?_, ?_⟩
      · intro i' hi'
        cases i' with
        | zero => exact fun hc0 => h (cand_cons_zero.mp hc0)
        | succ i'' => exact fun hc' => hli i'' (by omega) (cand_cons_succ.mp hc')
      · rw [hc, hcut]; simp

/-! ### Entries of `t.take (i+1) ++ [y]` -/

/-! ### `push` preserves normal forms -/

/-! ### The fixed points of `push` -/

/-! ### Absorption: pushing an entry that the cut index of `y` already sees changes nothing -/

/-! ### Skipping a window -/

end Lax689794Proofs.Seq

end

end SourceModule3

-- Lax689794Proofs.Chars.RealizeWinClaim
section SourceModule36

/-! ### `Lax689794Proofs.Chars.IntroWitness` -/

section

/-!
# The witnesses of a typical sequence (work package C4, part 2)

`witnesses a` (`Chars/Alg.lean`) runs the stack algorithm of `Seq.push` on pairs `(value, index)`.
`witnesses_spec`: the indices are strictly increasing, in range, and read off exactly `typical a`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-- The values of `wpush` are `push` of the values. -/
theorem wpush_map_fst : ∀ (st : List (ℕ × ℕ)) (y j : ℕ),
    (wpush st y j).map Prod.fst = push (st.map Prod.fst) y := by
  intro st y j
  induction st with
  | nil => simp [wpush, push, cut]
  | cons p t ih =>
    obtain ⟨x, i⟩ := p
    simp only [wpush, List.map_cons, push, cut]
    by_cases h : t.all (fun z => decide (InR z.1 x y)) = true
    · have h' : ∀ z ∈ t.map Prod.fst, InR z x y := by
        intro z hz
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
        have := List.all_eq_true.1 h p hp
        simpa using this
      rw [h, if_pos h']
      by_cases hte : t = [] ∧ x = y
      · obtain ⟨rfl, rfl⟩ := hte
        simp
      · have h2 : ¬ (t.isEmpty = true ∧ decide (x = y) = true) := by
          intro hh
          apply hte
          exact ⟨List.isEmpty_iff.1 hh.1, by simpa using hh.2⟩
        have h3 : ¬ (t.map Prod.fst = [] ∧ x = y) := by
          intro hh; apply hte
          exact ⟨by simpa using hh.1, hh.2⟩
        rw [if_neg h3]
        simp only [Bool.and_eq_true] at *
        rw [if_neg h2]
        simp
    · have h' : ¬ ∀ z ∈ t.map Prod.fst, InR z x y := by
        intro hh
        apply h
        rw [List.all_eq_true]
        intro p hp
        simpa using hh p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
      rw [if_neg h', if_neg (by simpa using h)]
      have := ih
      simp only [push] at this
      simp [this]

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeSeq` -/

/-!
# The witnesses cover the exact sequence (work package C5, part 1: sequences)

`witnesses a` (`Chars/Alg.lean`) runs the stack algorithm of `Seq.push` on pairs `(value, index)`.  Here we prove the
*covering property* of the final stack, which is what makes the cuts of `applyPlan` correct:

* `WInv pre st`: the stack `st` (pairs `(value, index)`) after processing `pre` has strictly increasing indices reading
  entries of `pre`, starts at index `0`, every entry of `pre` strictly between two consecutive stack indices lies in the
  interval spanned by their values, and every entry after the last stack index equals its value;
* `witnesses_cover`: the consequences for `w = witnesses a`, `y = typical a` (the three facts `F1`, `F2`, `F3` below).
-/

/-! ## intervals -/

/-! ## the invariant of the stack of pairs -/

/-! ## `wpush` preserves the invariant -/

/-! ## blocks of the witnesses and the upper index `ub` -/

/-! ## segments of `s` are dominated by the corresponding window of `y` -/

/-! ## the covering property of `witnesses a` -/

/-! ## the index map of a sequence and its witnesses -/

/-! ## cuts in coordinates -/

/-! ### `Lax689794Proofs.Chars.RealizeChain` -/

/-!
# The chain surgery of `applyPlan`, in coordinates (work package C5, part 2)

`processRun` cuts the chain of a run (at most twice: an optional *pre-cut* and an *end-cut*), then adds `v` to the nodes
between the two cuts.  Here we compute the resulting chain in the coordinates of `RealizeSeq`:

* `DupOf ns ns'` — `ns'` arises from `ns` by inserting copies (same bag, no junk) after some nodes (`dupAfter`);
* `processRun_chain` — the new chain is `L ++ M.map av ++ R` where `L ++ M ++ R` is a `DupOf` of the old chain and the
  bag sizes of `L`, `M`, `R` are `s.take a₁`, `(s.drop b₁).take (a₂ - b₁)`, `s.drop b₂` for the coordinates of the cuts.
-/

/-! ## `dupAfter` -/

/-! ## `cutAt` -/

/-! ## `addV` -/

/-! ## `processRun`: the chain in coordinates -/

/-! ### `Lax689794Proofs.Chars.RealizeNorm` -/

/-!
# Normal-form algebra for the realisation of the introduce step (work package C5, part 3)

* `prof_insert_of_free` — a `v`-free tree has the same profile with respect to `B` and `insert v B`;
* `chainToRT_append` — a chain is the nesting of its two halves;
* `chain_norm` — the normal form of the profile of a chain of nodes with a common label is `normF` of that label, the
  typical sequence of the bag sizes and the normalised profiles of the kids (the junk is pruned);
* `keep_of_mem_verts`, `le_maxEntry_normF_*` — survival of a subtree containing a new vertex, and of its entries.
-/

/-! ## profiles of `v`-free trees -/

/-! ## nesting of chains -/

/-! ## the profile of a chain -/

/-! ## survival -/

/-! ## adding one to sequences -/

/-! ### `Lax689794Proofs.Chars.RealizeTc` -/

/-!
# Connectedness by counting tops (work package C5, part 4)

`tc u t p` counts the *tops* of the occurrences of `u` in `t`: the nodes containing `u` whose parent does not (`p` says
whether the parent of the root contains `u`).  `RT.Conn t` holds iff every vertex has at most one top
(`conn_iff_tc`).  Counting is additive and insensitive to the duplication of a node (same bag), which makes the
connectedness of the realised decomposition a computation.
-/

/-! ## the per-vertex connectedness condition -/

/-! ## counting tops decides `CU` -/

/-! ## chains -/

/-! ## the new vertex -/

/-! ## vertices and bags of a chain -/

/-! ### `Lax689794Proofs.Chars.RealizeRun` -/

/-!
# The topology of the realised decomposition (work package C5, part 5)

`TI v t t'` collects what the introduction of the fresh vertex `v` does to a rooted tree `t`, turning it into `t'`
(same tree up to duplicated nodes, `v` added to a connected region, junk branches attached): vertex sets, bags, and the
number of tops of every vertex other than `v`.  We prove `TI` for a chain whose middle segment receives `v`
(`chain_region_TI`) and for a chain whose kids change (`chain_kids_TI`).
-/

/-! ## lists of kids -/

/-! ## duplicated chains -/

/-! ## a chain whose middle segment receives `v` -/

/-! ## the tops of the new vertex -/

/-! ### `Lax689794Proofs.Chars.RealizeRegion` -/

/-!
# The characteristic of a chain with a region (work package C5, part 6)

`region_norm`: the normal form of the profile (with respect to `insert v B`) of a chain `L ++ M⁺ ++ R` (the middle
segment `M` with `v` added) with kids `K'` equals the normal form of the *nested* raw characteristic
`regionQ` : run `S` (sizes of `L`) above run `S ∪ {v}` (sizes of `M⁺`) above run `S` (sizes of `R`) above the kids.
-/

/-! ### `Lax689794Proofs.Chars.RealizeWin` -/

/-!
# The region step `processRun` realises `winPlans` (work package C5, part 7)

Definitions of the run-level invariants (`RunOk`, `PRC`, `KC`) and the plan-level lemmas.
-/

/-! ## kid choices -/

/-! ## small lemmas -/

/-! ## the invariant of a processed run -/

/-! ### `Lax689794Proofs.Chars.RealizeEnd` -/

/-!
# The end-case of the region step (work package C5, part 8)

`pr_end`: `processRun v pre (endAt c₂)` realises the plan `top pre (endAt c₂)`.
-/

/-! ### `Lax689794Proofs.Chars.RealizeWhole` -/

/-!
# The whole-case of the region step (work package C5, part 9)

`kc_agg`: the aggregated invariants of a list of kids, processed or not; `pr_whole`: `processRun v pre (whole ps)`
realises the plan `top pre (whole ps)`.
-/

/-! ### `Lax689794Proofs.Chars.RealizeWinClaim` -/

/-!
# `winPlans` is realised by `processRun` (work package C5, part 10)
-/

end SourceModule36

-- Lax689794Proofs.Chars.Extract
section SourceModule42

/-! ### `Lax689794Proofs.Chars.RealizeBranch` -/

/-!
# The new branch of an attach plan (work package C5, part 11)

`branchRT v chain M` (a chain of nested bags ending in the leaf `M ∪ {v}`) versus `pathSubtree v chain M`: profile,
vertices, tops, entries.  `Nest chain M top` says the chain is nested inside `top` and ends above `M`.
-/

/-! ## tops -/

/-! ## vertices and bags -/

/-! ### `Lax689794Proofs.Chars.RealizeAttChain` -/

/-!
# Attaching the branch to a chain (work package C5, part 12)

Lemmas about `addJunk` and the topology `TI` of a chain with an attached branch.
-/

/-! ### `Lax689794Proofs.Chars.RealizeAtt` -/

/-!
# The attach step realises `attachPlans` (work package C5, part 13)
-/

/-! ### `Lax689794Proofs.Chars.RealizeIR` -/

section

/-!
# The realisation of an introduce plan along a path (work package C5, part 14)

`ir_claim`: every plan of `introPlans v N (charF x)` is realised by `applyRun v plan path x`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## descending through a kid -/

theorem modifyNth_mid {α : Type} (f : α → α) : ∀ (l1 : List α) (a : α) (l2 : List α),
    modifyNth f l1.length (l1 ++ a :: l2) = l1 ++ f a :: l2 := by
  intro l1
  induction l1 with
  | nil => intro a l2; rfl
  | cons k l1 ih => intro a l2; simp only [List.length_cons, List.cons_append, modifyNth]; rw [ih]

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeFinal` -/

/-!
# `applyPlan_spec`, `realIntro_spec`, `realize_intro` (work package C5)

The realisation of an introduce plan.  **Repair**: all three statements get the hypothesis
`hs : ∀ u ∈ c.under, adj u v = true → adj v u = true` (the neighbours of `v` below are read through `adj v ·` in
`NT.Good`, but the graph of the tree decomposition is the *symmetric* closure `Adj.graph`; without `hs` an edge
`{v, w}` present only as `adj w v` would need a bag containing `v` and `w ∉ c.bag`, which no realisation provides).
-/

/-! ### `Lax689794Proofs.Chars.TablesSound` -/

/-! ### `Lax689794Proofs.Chars.Extract` -/

end SourceModule42

-- Lax689794Proofs.Fun.ToVal
section SourceModule45

/-!
# typed views of values (`ToVal`), sizes `sz`, and maximal naturals `mx`

`toVal : α → Val` is injective.  Conventions: lists end in `nat 0`; `Bool` is `nat 0/1`; `Option`: `none = nat 0`,
`some a = cons (nat 1) (toVal a)`; products are `cons`; `Finset ℕ` is the strictly sorted list of its elements.
-/

namespace Lax689794Proofs.Fun

open ToVal

instance : ToVal Bool := ⟨fun b => .nat (if b then 1 else 0), by
  intro a b h
  cases a <;> cases b <;> simp_all⟩

/-! ### the `simp` set for `toVal` -/

section simps

variable {α β : Type} [ToVal α] [ToVal β]

@[simp] theorem toVal_nat (n : ℕ) : toVal n = Val.nat n := by rfl

@[simp] theorem toVal_bool (b : Bool) : toVal b = Val.nat (if b then 1 else 0) := by rfl

@[simp] theorem toVal_nil : toVal ([] : List α) = Val.nat 0 := by rfl

@[simp] theorem toVal_cons (a : α) (l : List α) : toVal (a :: l) = Val.cons (toVal a) (toVal l) := by rfl

@[simp] theorem toVal_pair (a : α) (b : β) : toVal (a, b) = Val.cons (toVal a) (toVal b) := by rfl

@[simp] theorem toVal_none : toVal (none : Option α) = Val.nat 0 := by rfl

@[simp] theorem toVal_some (a : α) : toVal (some a) = Val.cons (Val.nat 1) (toVal a) := by rfl

theorem toVal_finset (S : Finset ℕ) : toVal S = toVal (S.sort (· ≤ ·)) := rfl

end simps

/-! ### sizes and maximal naturals -/

theorem Val.size_pos (v : Val) : 0 < v.size := by cases v <;> simp [Val.size]

section sizes

variable {α β : Type} [ToVal α] [ToVal β]

theorem sz_pos (a : α) : 0 < sz a := Val.size_pos _

@[simp] theorem sz_nat (n : ℕ) : sz n = 1 := by rfl

@[simp] theorem sz_nil : sz ([] : List α) = 1 := by rfl

theorem sz_cons (a : α) (l : List α) : sz (a :: l) = sz a + sz l + 1 := rfl

@[simp] theorem sz_none : sz (none : Option α) = 1 := by rfl

theorem sz_some (a : α) : sz (some a) = sz a + 2 := by
  simp only [sz, toVal_some, Val.size]; omega

/-- size of a list: one terminal cell, plus one cons cell and the element size per element. -/
theorem sz_list (l : List α) : sz l = 1 + l.length + (l.map sz).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sz_cons, ih, List.length_cons, List.map_cons, List.sum_cons]; omega

theorem sz_list_nat (l : List ℕ) : sz l = 2 * l.length + 1 := by
  rw [sz_list]
  have : (l.map sz).sum = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  omega

theorem length_le_sz (l : List α) : l.length ≤ sz l := by rw [sz_list]; omega

theorem sz_tail_lt (a : α) (l : List α) : sz l < sz (a :: l) := by rw [sz_cons]; omega

theorem sz_head_lt (a : α) (l : List α) : sz a < sz (a :: l) := by rw [sz_cons]; have := sz_pos l; omega

theorem sz_append (l₁ l₂ : List α) : sz (l₁ ++ l₂) + 1 = sz l₁ + sz l₂ := by
  induction l₁ with
  | nil => simp; omega
  | cons a l ih => simp only [List.cons_append, sz_cons]; omega

theorem sz_finset (S : Finset ℕ) : sz S = 2 * S.card + 1 := by
  have : sz S = sz (S.sort (· ≤ ·)) := rfl
  rw [this, sz_list_nat, Finset.length_sort]

end sizes

end Lax689794Proofs.Fun

end SourceModule45

-- Lax689794Proofs.Fun.Kit
section SourceModule46

/-! ### `Lax689794Proofs.Fun.Meta` -/

section

/-!
# meta-theory of `Ev` / `EvL` / `Runs`

* determinism (value and cost),
* weakening in the bound `B` and in the function table `Δ` (`Δ ⊑ Δ'`),
* environment extension,
* `EvLe` (evaluation within a cost *bound*) and its constructor lemmas — the working interface of `ev_step`,
* congruence of `Runs` (`Runs.mono`, `Runs.mono_B`, `Runs.bind`, …).
-/

namespace Lax689794Proofs.Fun



theorem Ext.trans {Δ₁ Δ₂ Δ₃ : ℕ → Option Tm} (h₁ : Δ₁ ⊑ Δ₂) (h₂ : Δ₂ ⊑ Δ₃) : Δ₁ ⊑ Δ₃ :=
  fun f b h => h₂ f b (h₁ f b h)

theorem Ext.layer {base : ℕ → Option Tm} {lo : ℕ} (tbl : ℕ → Option Tm) (h : ∀ f b, base f = some b → f < lo) :
    base ⊑ layerΔ base lo tbl := by
  intro f b hf
  have := h f b hf
  simp [layerΔ, Nat.not_le.mpr this, hf]

theorem layerΔ_ge {base : ℕ → Option Tm} {lo f : ℕ} (tbl : ℕ → Option Tm) (hf : lo ≤ f) :
    layerΔ base lo tbl f = tbl f := by simp [layerΔ, hf]

theorem lookupL_mem {es : List (ℕ × Tm)} {f : ℕ} {b : Tm} (h : lookupL es f = some b) : ∃ p ∈ es, p.1 = f := by
  induction es with
  | nil => simp [lookupL] at h
  | cons e es ih =>
    obtain ⟨i, t⟩ := e
    by_cases hi : i = f
    · exact ⟨(i, t), by simp, hi⟩
    · simp only [lookupL, hi, if_false] at h
      obtain ⟨p, hp, hpf⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, hpf⟩

theorem lookupL_lt {es : List (ℕ × Tm)} {size : ℕ} (hes : ∀ p ∈ es, p.1 < size) {f : ℕ} {b : Tm}
    (h : lookupL es f = some b) : f < size := by
  obtain ⟨p, hp, rfl⟩ := lookupL_mem h
  exact hes p hp

/-! ### weakening -/

/-! ### determinism -/

/-! ### environment extension -/

/-! ### evaluation within a cost bound -/

/-- `t` evaluates to `v` in at most `c` steps. -/
def EvLe (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (t : Tm) (v : Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, Ev Δ B ρ t v c'

/-- The argument list evaluates to `vs` in at most `c` steps. -/
def EvLL (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (ts : List Tm) (vs : List Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, EvL Δ B ρ ts vs c'

theorem Ev.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {t : Tm} {v : Val} {c : ℕ} (h : Ev Δ B ρ t v c) :
    EvLe Δ B ρ t v c := ⟨c, Nat.le_refl _, h⟩

theorem EvL.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {ts : List Tm} {vs : List Val} {c : ℕ}
    (h : EvL Δ B ρ ts vs c) : EvLL Δ B ρ ts vs c := ⟨c, Nat.le_refl _, h⟩

namespace EvLe

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem mono {t : Tm} {v : Val} {c c' : ℕ} (h : EvLe Δ B ρ t v c) (hc : c ≤ c') : EvLe Δ B ρ t v c' := by
  obtain ⟨d, hd, e⟩ := h; exact ⟨d, Nat.le_trans hd hc, e⟩

theorem lit {n : ℕ} {v : Val} (h : n < B) (hv : v = .nat n) : EvLe Δ B ρ (.lit n) v 1 := hv ▸ (Ev.lit h).le

theorem var {i : ℕ} {v : Val} (h : ρ[i]? = some v) : EvLe Δ B ρ (.var i) v 1 := (Ev.var h).le

theorem add {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m + n < B) (hv : v = .nat (m + n)) :
    EvLe Δ B ρ (.add a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .add e₁ e₂ hm⟩

theorem sub {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (m - n)) :
    EvLe Δ B ρ (.sub a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .sub e₁ e₂⟩

theorem mul {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m * n < B) (hv : v = .nat (m * n)) :
    EvLe Δ B ρ (.mul a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .mul e₁ e₂ hm⟩

theorem lt {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m < n then 1 else 0)) :
    EvLe Δ B ρ (.lt a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .lt e₁ e₂⟩

theorem eq {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m = n then 1 else 0)) :
    EvLe Δ B ρ (.eq a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .eq e₁ e₂⟩

theorem cons {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B ρ b v c₂) :
    EvLe Δ B ρ (.cons a b) (.cons u v) (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .cons e₁ e₂⟩

theorem fst {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.fst a) u (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .fst e⟩

theorem snd {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.snd a) v (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .snd e⟩

theorem isNatT {a : Tm} {n c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat n) c) (hv : v = .nat 1) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatT e⟩

theorem isNatF {a : Tm} {u w : Val} {c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.cons u w) c) (hv : v = .nat 0) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatF e⟩

theorem iteT {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n ≠ 0)
    (ht : EvLe Δ B ρ t v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := ht
  exact ⟨d₁ + d₂ + 1, by omega, .iteT e₁ hn e₂⟩

theorem iteF {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n = 0)
    (he : EvLe Δ B ρ e v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  subst hn
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := he
  exact ⟨d₁ + d₂ + 1, by omega, .iteF e₁ e₂⟩

theorem letE {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B (u :: ρ) b v c₂) :
    EvLe Δ B ρ (.letE a b) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .letE e₁ e₂⟩

theorem call {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₁ c₂ : ℕ}
    (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body) (hb : EvLe Δ B vs body v c₂) :
    EvLe Δ B ρ (.call f args) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .call e₁ hf e₂⟩

theorem callv {ft : Tm} {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₀ c₁ c₂ : ℕ}
    (hft : EvLe Δ B ρ ft (.nat f) c₀) (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body)
    (hb : EvLe Δ B vs body v c₂) : EvLe Δ B ρ (.callv ft args) v (c₀ + c₁ + c₂ + 1) := by
  obtain ⟨d₀, h₀, e₀⟩ := hft; obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₀ + d₁ + d₂ + 1, by omega, .callv e₀ e₁ hf e₂⟩

end EvLe

namespace EvLL

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem nil : EvLL Δ B ρ [] [] 0 := EvL.nil.le

theorem cons {t : Tm} {ts : List Tm} {v : Val} {vs : List Val} {c₁ c₂ : ℕ} (ht : EvLe Δ B ρ t v c₁)
    (hts : EvLL Δ B ρ ts vs c₂) : EvLL Δ B ρ (t :: ts) (v :: vs) (c₁ + c₂) := by
  obtain ⟨d₁, h₁, e₁⟩ := ht; obtain ⟨d₂, h₂, e₂⟩ := hts
  exact ⟨d₁ + d₂, by omega, .cons e₁ e₂⟩

end EvLL

/-! ### `Runs` -/

namespace Runs

variable {Δ : ℕ → Option Tm} {B f : ℕ} {xs : List Val} {y : Val} {c : ℕ}

theorem mk {body : Tm} (hf : Δ f = some body) (h : EvLe Δ B xs body y c) : Runs Δ B f xs y c :=
  ⟨body, hf, h⟩

/-- the call of a function inside a term. -/
theorem evle {ρ : List Val} {args : List Tm} {c₁ : ℕ} (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.call f args) y (c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.call hargs hb h

theorem evle_v {ρ : List Val} {ft : Tm} {args : List Tm} {c₀ c₁ : ℕ} (hft : EvLe Δ B ρ ft (.nat f) c₀)
    (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.callv ft args) y (c₀ + c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.callv hft hargs hb h

end Runs

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Kit` -/

/-!
# The `ev_*` tactic kit

Goals of the form `EvLe Δ B ρ t v c` (term `t` evaluates to `v` within cost `c`) are discharged by

* `ev_start` : replaces the cost bound `c` by a metavariable (the exact cost, assembled bottom-up) and leaves
  the side goal `?c ≤ c` **last** (close it with `omega`/`nlinarith` after everything else);
* `ev_step`  : one construct — `lit var add sub mul lt eq cons fst snd isNat(T/F) ite(T/F) letE`, and argument lists;
* `ev_run`   : `repeat' ev_step`, leaving only side goals (`n < B`, `ρ[i]? = some v`, `n ≠ 0`, …);
* `ev_side`  : closes the standard side goals (`rfl`, `simp`, `omega`, `decide`);
* `ev_call h`, `ev_callv h` : a call of a function whose behaviour is a `Runs` fact `h`.

`ite` needs the branch: `ev_iteT` / `ev_iteF`.
-/

end SourceModule46

-- Lax689794Proofs.Fun.Lib1
section SourceModule47

/-!
# F1, layer 1: first-order list combinators as F-functions

Function ids `0 … 63` are reserved for the library (layer 1: `0 … 31`).  Every function is a `Tm` body over the
argument list (de Bruijn: `var 0` is the first argument).  Lemmas are stated for every table `Δ` extending
`Lib1.Δ` (`Lib1.Δ ⊑ Δ`).  Costs are upper bounds on the number of constructs evaluated by the *body*
(the `Runs` convention).  Naturals produced must be `< B`; the hypotheses say how large `B` must be.
-/

namespace Lax689794Proofs.Fun

namespace Lib1

open ToVal

/-- The layer-1 function table. -/
def Δ : ℕ → Option Tm := fun f =>
  match f with
  | 0 => some appendTm | 1 => some lengthTm | 2 => some nthTm | 3 => some takeTm | 4 => some dropTm
  | 5 => some mapTm | 6 => some filterTm | 7 => some foldlTm | 8 => some flatMapTm | 9 => some anyTm
  | 10 => some allTm | 11 => some rangeAuxTm | 12 => some rangeTm | 13 => some zipTm | 14 => some eqVTm
  | 15 => some memTm | 16 => some minTm | 17 => some maxTm
  | _ => none

/-- the layer occupies exactly the ids below `size`. -/
abbrev size : ℕ := 18

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 18 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ; split <;> first | rfl | omega
  rw [this] at h; cases h

variable {Δ' : ℕ → Option Tm}

theorem Δ_append : Δ fAppend = some appendTm := rfl

theorem Δ_length : Δ fLength = some lengthTm := rfl

theorem Δ_take : Δ fTake = some takeTm := rfl

theorem Δ_drop : Δ fDrop = some dropTm := rfl

theorem Δ_map : Δ fMap = some mapTm := rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem append_runs (xs ys : List α) :
    Runs Δ' B fAppend [toVal xs, toVal ys] (toVal (xs ++ ys)) (10 * xs.length + 4) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs6167_9 ?hrun6167_9);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp; omega

theorem length_runs (xs : List α) (hB : 8 * xs.length + 8 < B) :
    Runs Δ' B fLength [toVal xs] (toVal xs.length) (8 * xs.length + 5) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a xs ih =>
    simp only [List.length_cons] at hB
    have ih := ih (by omega)
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.add;
       apply Runs.evle ?hargs6600_7 ?hrun6600_7; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.lit; omega; rfl; omega; rfl)
    · simp; omega

theorem take_runs (n : ℕ) (xs : List α) (hB : 1 < B) :
    Runs Δ' B fTake [toVal n, toVal xs] (toVal (xs.take n)) (20 * min n xs.length + 12) := by
  induction xs generalizing n with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_take) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; simp)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_take) ?_
    cases n with
    | zero =>
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.lit; omega; rfl)
      · simp
    | succ n =>
      have ih := ih n
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply Runs.evle ?hargs7103_18 ?hrun7103_18);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.sub);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.lit);
         (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
         (on_goal 10 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl);
         (on_goal 4 => assumption); rfl)
      · simp; omega

theorem drop_runs (n : ℕ) (xs : List α) (hB : 1 < B) :
    Runs Δ' B fDrop [toVal n, toVal xs] (toVal (xs.drop n)) (20 * min n xs.length + 12) := by
  induction xs generalizing n with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_drop) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; simp)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_drop) ?_
    cases n with
    | zero =>
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.var; rfl)
      · simp
    | succ n =>
      have ih := ih n
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply Runs.evle ?hargs7608_15 ?hrun7608_15; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.sub); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLe.lit); (on_goal 8 => apply EvLL.cons);
         (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
         (on_goal 10 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => omega);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp; omega

theorem map_runs (fid : ℕ) (ctx : Val) (g : α → β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fMap [.nat fid, ctx, toVal l] (toVal (l.map g)) (20 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle_v ?hft8204_7 ?hargs8204_7 ?hrun8204_7; (on_goal 6 => apply EvLe.var);
       (on_goal 5 => rfl); (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption);
       apply Runs.evle ?hargs8204_19 ?hrun8204_19; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp; omega

end proofs

end Lib1

end Lax689794Proofs.Fun

end SourceModule47

-- Lax689794Proofs.Fun.Lib2
section SourceModule48

/-!
# F1, layer 2: `foldr`, `reverse`, `dedup`, insertion sort (= `List.mergeSort` on total preorders)

Ids `32 …`.  Extends `Lib1.Δ` through `layerΔ`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib2

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 32 => some foldrTm | 33 => some revAuxTm | 34 => some reverseTm | 35 => some dedupTm
  | 36 => some insTm | 37 => some isortTm | _ => none

/-- The layer-2 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib1.Δ 32 tbl

abbrev size : ℕ := 38

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 38 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have : ¬ 32 ≤ f → Lib1.Δ f = none := fun h32 => by omega
    by_cases h32 : 32 ≤ f
    · simp only [h32, if_true]; unfold tbl; split <;> first | rfl | omega
    · omega
  rw [this] at h; cases h

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib1.Δ_lt h; simp [Lib1.size] at this; omega)

end Lib2

end Lax689794Proofs.Fun

end SourceModule48

-- Lax689794Proofs.Fun.Lib4
section SourceModule49

/-! ### `Lax689794Proofs.Fun.Lib3` -/

section

/-!
# F1, layer 3: `Finset ℕ` as strictly sorted lists — membership, insert, erase, union, inter, diff, subset

Ids `48 …`.  The functions run on raw lists (`unionL`, …, no sortedness needed for the *cost*); on strictly sorted lists
they implement the `Finset` operations (`toVal (S ∪ T)` etc.).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib3

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 48 => some memSTm | 49 => some insertSTm | 50 => some eraseSTm | 51 => some unionSTm
  | 52 => some interSTm | 53 => some diffSTm | 54 => some subsetSTm | _ => none

/-- The layer-3 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib2.Δ 48 tbl

abbrev size : ℕ := 55

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 55 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h48 : 48 ≤ f := by omega
    simp only [h48, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib2.Δ_lt h; simp [Lib2.size] at this; omega)

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib2.ext1 ext2

theorem Δ_insertS : Δ fInsertS = some insertSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fInsertS by decide)]; rfl

/-! ### the list-level functions (same recursion as the F bodies) -/

/-- `a ∈ xs`, scanning a sorted list only up to the first element `≥ a`. -/
def memL (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => if a < x then false else if a = x then true else memL a xs

def insertL (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | x :: xs => if a < x then a :: x :: xs else if a = x then x :: xs else x :: insertL a xs

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem insertL_runs (a : ℕ) (xs : List ℕ) :
    Runs Δ' B fInsertS [toVal a, toVal xs] (toVal (insertL a xs)) (40 * xs.length + 20) := by
  fun_induction insertL a xs with
  | case1 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · simp
  | case2 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · simp
  | case3 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp; apply EvLe.iteT; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp; apply EvLe.var; rfl)
    · simp
  | case4 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp [ * ]; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs9754_27 ?hrun9754_27);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

end proofs

theorem mem_insertL (a : ℕ) (xs : List ℕ) (b : ℕ) : b ∈ insertL a xs ↔ b = a ∨ b ∈ xs := by
  fun_induction insertL a xs with
  | case1 => simp
  | case2 x xs h => simp
  | case3 => simp
  | case4 x xs h1 h2 ih => simp [ih]; tauto

theorem sorted_insertL (a : ℕ) (xs : List ℕ) (hx : xs.Pairwise (· < ·)) : (insertL a xs).Pairwise (· < ·) := by
  fun_induction insertL a xs with
  | case1 => simp
  | case2 x xs h =>
    have hx' := List.pairwise_cons.mp hx
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, hx⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h
    · have := hx'.1 b hb; omega
  | case3 => simpa using hx
  | case4 x xs h1 h2 ih =>
    have hx' := List.pairwise_cons.mp hx
    have := ih hx'.2
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, this⟩
    have hb' : b = a ∨ b ∈ xs := (mem_insertL a xs b).mp hb
    rcases hb' with rfl | hb'
    · omega
    · exact hx'.1 b hb'

/-! ### the `Finset` operations -/

theorem sorted_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort S (· ≤ ·)
  have h2 := Finset.sort_nodup S (· ≤ ·)
  have := (List.pairwise_and_iff.mpr ⟨h1, List.nodup_iff_pairwise_ne.mp h2⟩)
  exact this.imp (fun ⟨a, b⟩ => lt_of_le_of_ne a b)

/-- a strictly sorted list with the members of `S` is the view of `S`. -/
theorem toVal_finset_of_sorted {S : Finset ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) (h : ∀ a, a ∈ S ↔ a ∈ l) :
    toVal S = toVal l := by
  have hS : S = l.toFinset := by ext a; simp [h]
  have hnd : l.Nodup := hl.imp (fun h => ne_of_lt h)
  have hs : S.sort (· ≤ ·) = l := by
    rw [hS]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr (hl.imp (fun h => le_of_lt h))
  rw [toVal_finset, hs]

section proofs2

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem insert_runs (a : ℕ) (S : Finset ℕ) :
    Runs Δ' B fInsertS [toVal a, toVal S] (toVal (insert a S)) (40 * S.card + 20) := by
  have h := insertL_runs hΔ B a (S.sort (· ≤ ·))
  rw [Finset.length_sort] at h
  have e : toVal (insert a S) = toVal (insertL a (S.sort (· ≤ ·))) :=
    toVal_finset_of_sorted (sorted_insertL _ _ (sorted_sort S))
      (fun b => by simp [mem_insertL])
  rw [e]; exact h

end proofs2

end Lib3

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Lib4` -/

section

/-!
# F1, layer 4: `find?`, `findSome?`, `filterMap`, `sum`, `head?`, `toFinset`, `sublists`, `card`

Ids `64 …`.  `Option`: `none = nat 0`, `some a = cons (nat 1) (toVal a)`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib4

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 64 => some findTm | 65 => some findSomeTm | 66 => some filterMapTm | 67 => some sumTm
  | 68 => some headTm | 69 => some toFinsetTm | 70 => some sublistsTm | 71 => some pairUpTm | _ => none

/-- The layer-4 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib3.Δ 64 tbl

abbrev size : ℕ := 72

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 72 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h64 : 64 ≤ f := by omega
    simp only [h64, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib3.Δ_lt h; simp [Lib3.size] at this; omega)

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib3.ext1 ext3

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem card_runs (S : Finset ℕ) (hB : 8 * S.card + 8 < B) :
    Runs Δ' B Lib1.fLength [toVal S] (toVal S.card) (8 * S.card + 5) := by
  have h := Lib1.length_runs (Ext.trans ext1 hΔ) B (S.sort (· ≤ ·)) (by rw [Finset.length_sort]; exact hB)
  rw [Finset.length_sort] at h
  exact h

end proofs

end Lib4

end Lax689794Proofs.Fun

end

end SourceModule49

-- Lax689794Proofs.Fun.Lib
section SourceModule50

/-! ### `Lax689794Proofs.Fun.Embeds` -/

/-! ### `Fits` -/

/-! ### term-level embeddings -/

/-! ### `Lax689794Proofs.Fun.Lib` -/

section

/-!
# The F library as one table

`Lib.entries` is the library as a finite association list (ids `0 … 71`; **ids `0 … 127` are reserved for the
library**), `Lib.Δ = lookupL Lib.entries`.  Algorithm-specific functions use ids `≥ 128`:

    def eTbl : ℕ → Option Tm := …            -- ids ≥ 128 only
    def algΔ : ℕ → Option Tm := layerΔ Lib.Δ 128 eTbl       -- `Lib.Δ ⊑ algΔ`   (`Lib.ext_layer`)

Several owners: give each a disjoint id range and a table `eTbl₁, eTbl₂ : ℕ → Option Tm`; the assembly uses
`layerΔ Lib.Δ 128 (orElseΔ eTbl₁ eTbl₂)` and `Ext.layer_mono (Ext.orElse_left …)` /
`Ext.layer_mono (Ext.orElse_right …)` to see that it extends each owner's own `layerΔ Lib.Δ 128 eTbl_i`.
All library lemmas take `hΔ : Lib_i.Δ ⊑ Δ'`; `Lib.ext1 … Lib.ext4` turn `Lib.Δ ⊑ Δ'` into that.
-/

namespace Lax689794Proofs.Fun

namespace Lib

open Lib1 Lib2 Lib3 Lib4

theorem entries_lt : ∀ p ∈ entries, p.1 < reserved := by
  unfold entries; decide

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < reserved := lookupL_lt entries_lt h

/-- the layered tables of the individual files are all contained in the library table -/
theorem ext4 : Lib4.Δ ⊑ Δ := by
  intro f b h
  have hf : f < Lib4.size := Lib4.Δ_lt h
  have h72 : f < 72 := hf
  interval_cases f <;> first | (rw [← h]; rfl) | (exfalso; simp [Lib4.Δ, layerΔ, Lib3.Δ, Lib2.Δ, Lib1.Δ, Lib4.tbl, Lib3.tbl, Lib2.tbl] at h)

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.trans Lib4.ext3 ext4

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib4.ext1 ext4

theorem ext_extend (tbl : ℕ → Option Tm) : Δ ⊑ extend tbl := Ext.layer tbl (fun _ _ h => Δ_lt h)

end Lib

end Lax689794Proofs.Fun

end

end SourceModule50

-- Lax689794Proofs.Fun.E1Seq
section SourceModule51

/-!
# E1 (layer A): the typical-sequence stack algorithm and `domB` as F-functions

Ids `128 …`.  `inR`, `allInR`, `cut`, `push`, `typical`, `domB` (the lattice-path recursion, exponential in the length
exactly as the Lean function).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1A

open ToVal Lib1 Lax689794Proofs.Seq

abbrev size : ℕ := 137

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 137 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h128 : 128 ≤ f := by omega
    simp only [h128, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extLib : Lib.Δ ⊑ Δ := Ext.layer tbl (fun f b h => Lib.Δ_lt h)

theorem Δ_inR : Δ fInR = some inRTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fInR by decide)]; rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem inR_runs (hB : 1 < B) (z x y : ℕ) :
    Runs Δ' B fInR [toVal z, toVal x, toVal y] (toVal (decide (InR z x y))) 40 := by
  refine Runs.mk (hΔ _ _ Δ_inR) ?_
  by_cases hxy : x < y <;> by_cases h1 : z < x <;> by_cases h2 : y < z <;>
    by_cases h3 : z < y <;> by_cases h4 : x < z <;>
    rcases (by tauto : InR z x y ∨ ¬ InR z x y) with hI | hI <;>
    first
    | (exfalso; omega)
    | (exfalso; unfold InR at hI; omega)
    | (simp only [hI, decide_true, decide_false]
       apply EvLe.mono
       · (first
          | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.lit; omega; rfl) <;> assumption)
          | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
               (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl;
               rfl; simp [ * ]) <;> assumption)
          | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
               (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl;
               rfl; simp [ * ]) <;> assumption)
          | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.lit; omega; rfl) <;> assumption))
       · omega)

omit hΔ in
theorem length_cut_le : ∀ (t : List ℕ) (y : ℕ), (cut t y).length ≤ t.length
  | [], _ => by simp [cut]
  | x :: t, y => by
    unfold cut
    split_ifs with h1 h2
    · simp
    · simp
    · have := length_cut_le t y
      simp only [List.length_cons]; omega

end proofs

end E1A

end Lax689794Proofs.Fun

end SourceModule51

-- Lax689794Proofs.Fun.E1
section SourceModule55

/-! ### `Lax689794Proofs.Fun.E1Wit` -/

section

/-!
# E1 (layer B): `witnesses` (the witness positions of the typical sequence)

Ids `137 …`: `allInRP`, `wpush`, `witnessesAux`, `sndF`, `witnesses`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1B

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars E1A

abbrev size : ℕ := 142

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 142 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h137 : 137 ≤ f := by omega
    simp only [h137, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extA : E1A.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E1A.Δ_lt h; simp [E1A.size] at this; omega)

theorem extLib : Lib.Δ ⊑ Δ := Ext.trans E1A.extLib extA

theorem Δ_allInRP : Δ fAllInRP = some allInRPTm := by simp [Δ, layerΔ_ge tbl (show 137 ≤ fAllInRP by decide)]; rfl

theorem Δ_wpush : Δ fWpush = some wpushTm := by simp [Δ, layerΔ_ge tbl (show 137 ≤ fWpush by decide)]; rfl

theorem Δ_witAux : Δ fWitAux = some witAuxTm := by simp [Δ, layerΔ_ge tbl (show 137 ≤ fWitAux by decide)]; rfl

theorem Δ_sndF : Δ fSndF = some sndFTm := by simp [Δ, layerΔ_ge tbl (show 137 ≤ fSndF by decide)]; rfl

theorem Δ_witnesses : Δ fWitnesses = some witnessesTm := by
  simp [Δ, layerΔ_ge tbl (show 137 ≤ fWitnesses by decide)]; rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem allInRP_runs (hB : 1 < B) (x y : ℕ) (l : List (ℕ × ℕ)) :
    Runs Δ' B fAllInRP [toVal l, toVal x, toVal y] (toVal (l.all (fun z => decide (InR z.1 x y))))
      (60 * l.length + 6) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_allInRP) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons z l ih =>
    have h1 := E1A.inR_runs (Ext.trans extA hΔ) B hB z.1 x y
    refine Runs.mk (hΔ _ _ Δ_allInRP) ?_
    by_cases hz : InR z.1 x y
    · simp only [hz, decide_true] at h1
      simp only [List.all_cons, hz, decide_true, Bool.true_and]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle ?hargs3798_7 ?hrun3798_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
         apply Runs.evle ?hargs3798_22 ?hrun3798_22; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [List.length_cons]; omega
    · simp only [hz, decide_false] at h1
      simp only [List.all_cons, hz, decide_false, Bool.false_and]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle ?hargs3982_7 ?hrun3982_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); rfl;
         apply EvLe.lit; omega; rfl)
      · simp only [List.length_cons]; omega

omit hΔ in
theorem wpush_cons (x i : ℕ) (t : List (ℕ × ℕ)) (y j : ℕ) : wpush ((x, i) :: t) y j =
    if t.all (fun z => decide (InR z.1 x y)) then
      (if t.isEmpty && decide (x = y) then [(x, i)] else [(x, i), (y, j)])
    else (x, i) :: wpush t y j := by rw [wpush]

omit hΔ in
theorem length_wpush_le : ∀ (st : List (ℕ × ℕ)) (y j : ℕ), (wpush st y j).length ≤ st.length + 1
  | [], y, j => by simp [wpush]
  | (x, i) :: t, y, j => by
    unfold wpush
    split_ifs with h1 h2
    · simp
    · simp
    · have := length_wpush_le t y j
      simp only [List.length_cons]; omega

theorem wpush_runs (hB : 1 < B) (y j : ℕ) (st : List (ℕ × ℕ)) :
    Runs Δ' B fWpush [toVal st, toVal y, toVal j] (toVal (wpush st y j)) (70 * (st.length + 1) ^ 2) := by
  induction st with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_wpush) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLe.lit); rfl; rfl; omega; rfl)
    · simp [wpush]
  | cons p t ih =>
    obtain ⟨x, i⟩ := p
    have h1 := allInRP_runs hΔ B hB x y t
    refine Runs.mk (hΔ _ _ Δ_wpush) ?_
    by_cases hall : t.all (fun z => decide (InR z.1 x y)) = true
    · simp only [hall] at h1
      by_cases hc : t = [] ∧ x = y
      · obtain ⟨rfl, rfl⟩ := hc
        have hw : wpush [(x, i)] x j = [(x, i)] := by rw [wpush_cons]; simp
        rw [hw]
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
           apply Runs.evle ?hargs5358_7 ?hrun5358_7; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
           (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
           (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.iteT;
           apply EvLe.mul; apply EvLe.isNatT; apply EvLe.snd; apply EvLe.var; rfl;
           (on_goal 2 => apply EvLe.eq); (on_goal 2 => apply EvLe.fst);
           (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
           (on_goal 5 => apply EvLe.var); rfl; rfl; rfl; rfl; simp [ * ]; rfl; simp;
           apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
           rfl; omega; rfl)
        · simp
      · have hc' : (t.isEmpty && decide (x = y)) = false := by
          cases t <;> simp_all
        have hw : wpush ((x, i) :: t) y j = [(x, i), (y, j)] := by
          rw [wpush_cons, if_pos hall, hc']; simp
        rw [hw]
        by_cases ht : t = []
        · subst ht
          have hxy : ¬ x = y := fun h => hc ⟨rfl, h⟩
          have hB0 : 0 < B := by omega
          apply EvLe.mono
          · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
             apply Runs.evle ?hargs5787_7 ?hrun5787_7; (on_goal 5 => apply EvLL.cons);
             (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
             (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
             (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
             (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
             (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
             (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.iteF;
             apply EvLe.mul; apply EvLe.isNatT; apply EvLe.snd; apply EvLe.var; rfl;
             (on_goal 2 => apply EvLe.eq); (on_goal 2 => apply EvLe.fst);
             (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
             (on_goal 5 => apply EvLe.var); rfl; rfl; rfl; rfl; simp [ * ]; rfl;
             simp [ * ]; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
             (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.cons);
             (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var);
             (on_goal 5 => apply EvLe.lit); rfl; rfl; rfl; omega; rfl)
          · simp
        · obtain ⟨w, t', rfl⟩ := List.exists_cons_of_ne_nil ht
          apply EvLe.mono
          · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
             apply Runs.evle ?hargs5912_7 ?hrun5912_7; (on_goal 5 => apply EvLL.cons);
             (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
             (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
             (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
             (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
             (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
             (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.iteF;
             apply EvLe.mul; apply EvLe.isNatF; apply EvLe.snd; apply EvLe.var; rfl;
             (on_goal 2 => apply EvLe.eq); (on_goal 2 => apply EvLe.fst);
             (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
             (on_goal 5 => apply EvLe.var); rfl; rfl; rfl; rfl; omega; rfl; simp;
             apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
             (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.cons);
             (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var);
             (on_goal 5 => apply EvLe.lit); rfl; rfl; rfl; omega; rfl)
          · simp only [List.length_cons]; nlinarith [Nat.zero_le t'.length]
    · have hall' : t.all (fun z => decide (InR z.1 x y)) = false := by simpa using hall
      simp only [hall'] at h1
      have hw : wpush ((x, i) :: t) y j = (x, i) :: wpush t y j := by
        rw [wpush_cons, if_neg hall]
      rw [hw]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle ?hargs6260_7 ?hrun6260_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
         (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
         (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.cons; apply EvLe.fst;
         apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs6260_26 ?hrun6260_26);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le t.length]

theorem witAux_runs (hB : 1 < B) : ∀ (l : List ℕ) (st : List (ℕ × ℕ)) (j k : ℕ), st.length ≤ k →
    j + l.length + 2 < B →
    Runs Δ' B fWitAux [toVal j, toVal st, toVal l] (toVal (witnessesAux j st l))
      (100 * (l.length + 1) * (k + l.length + 1) ^ 2) := by
  intro l
  induction l with
  | nil =>
    intro st j k _ _
    refine Runs.mk (hΔ _ _ Δ_witAux) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp only [List.length_nil]; nlinarith [Nat.zero_le k]
  | cons y l ih =>
    intro st j k hk hjB
    have h1 := wpush_runs hΔ B hB y j st
    have hl := length_wpush_le st y j
    have h2 := ih (wpush st y j) (j + 1) (k + 1) (by omega) (by simp only [List.length_cons] at hjB; omega)
    refine Runs.mk (hΔ _ _ Δ_witAux) ?_
    simp only [witnessesAux]
    have hjB' : j + 1 < B := by simp only [List.length_cons] at hjB; omega
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs7219_6 ?hrun7219_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.add); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLe.lit); (on_goal 9 => apply EvLL.cons);
       (on_goal 9 => apply Runs.evle ?hargs7219_12 ?hrun7219_12);
       (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
       (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.fst);
       (on_goal 12 => apply EvLe.var); (on_goal 14 => apply EvLL.cons);
       (on_goal 14 => apply EvLe.var); (on_goal 15 => exact EvLL.nil); (on_goal 11 => rfl);
       (on_goal 11 => rfl); (on_goal 11 => rfl); (on_goal 11 => assumption);
       (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.snd);
       (on_goal 9 => apply EvLe.var); (on_goal 11 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [List.length_cons]
      have h3 : (st.length + 1) ^ 2 ≤ (k + (l.length + 1) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h4 : (k + 1 + l.length + 1) = (k + (l.length + 1) + 1) := by omega
      rw [h4] at h2
      nlinarith [Nat.zero_le l.length, Nat.zero_le k, Nat.zero_le (l.length * (k + (l.length + 1) + 1) ^ 2)]

omit hΔ in
theorem length_witAux_le : ∀ (l : List ℕ) (st : List (ℕ × ℕ)) (j : ℕ),
    (witnessesAux j st l).length ≤ st.length + l.length
  | [], st, j => by simp [witnessesAux]
  | y :: l, st, j => by
    simp only [witnessesAux, List.length_cons]
    have h1 := length_witAux_le l (wpush st y j) (j + 1)
    have h2 := length_wpush_le st y j
    omega

theorem sndF_runs (hB : 1 < B) (ctx : Val) (p : ℕ × ℕ) :
    Runs Δ' B fSndF [ctx, toVal p] (toVal p.2) 3 := by
  refine Runs.mk (hΔ _ _ Δ_sndF) ?_
  apply EvLe.mono
  · (apply EvLe.snd; apply EvLe.var; rfl)
  · omega

theorem witnesses_runs (a : List ℕ) (hj : a.length + 150 < B) :
    Runs Δ' B fWitnesses [toVal a] (toVal (witnesses a)) (150 * (a.length + 1) ^ 3) := by
  have hB : 1 < B := by omega
  have h1 := witAux_runs hΔ B hB a [] 0 0 (by simp) (by omega)
  have hl := length_witAux_le a [] 0
  simp only [List.length_nil, zero_add] at hl
  have h2 := Lib1.map_runs (Ext.trans Lib.ext1 (Ext.trans extLib hΔ)) B fSndF (Val.nat 0) Prod.snd (fun _ => 3)
    (witnessesAux 0 [] a) (fun p _ => sndF_runs hΔ B hB _ p)
  have hs : ((witnessesAux 0 [] a).map (fun _ => 3)).sum = 3 * (witnessesAux 0 [] a).length := by
    generalize witnessesAux 0 [] a = m
    induction m with
    | nil => simp
    | cons x m ih => simp [ih]; omega
  rw [hs] at h2
  have hsB : fSndF < B := by show 140 < B; omega
  refine Runs.mk (hΔ _ _ Δ_witnesses) ?_
  show EvLe Δ' B _ witnessesTm (toVal ((witnessesAux 0 [] a).map Prod.snd)) _
  simp only [zero_add, List.length_nil] at h1
  have e : 100 * (a.length + 1) * (a.length + 1) ^ 2 = 100 * (a.length + 1) ^ 3 := by ring
  rw [e] at h1
  apply EvLe.mono
  · (apply Runs.evle ?hargs9213_0 ?hrun9213_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply Runs.evle ?hargs9213_6 ?hrun9213_6);
     (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
     (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.lit);
     (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
     (on_goal 13 => exact EvLL.nil); (on_goal 8 => omega); (on_goal 8 => rfl);
     (on_goal 8 => omega); (on_goal 8 => rfl); (on_goal 8 => rfl); (on_goal 8 => assumption);
     (on_goal 6 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · have : a.length + 1 ≤ (a.length + 1) ^ 3 := by
      calc a.length + 1 = (a.length + 1) ^ 1 := by simp
        _ ≤ (a.length + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega

end proofs

end E1B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1Lat` -/

section

/-!
# E1 (layer C): the lattice dynamic programme `latticeStates` / `ringTypList`

Ids `142 …`.  The functions are the Lean ones (`dedupKey`, `cellOf`, `rowCells`, `latticeRows`, `latticeStates`,
`ringTypList`); the cost is stated in terms of the bounds `4^(L₁+L₂+1)` (number of states of a cell,
`Size/Lattice.lean`) and `2(L₁+L₂)+1` (length of a state's typical sequence), `L₁, L₂` bounding the entries of `a`, `b`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1C

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Chars.CT E1A E1B

abbrev size : ℕ := 154

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 154 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h142 : 142 ≤ f := by omega
    simp only [h142, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extB : E1B.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E1B.Δ_lt h; simp [E1B.size] at this; omega)

theorem extA : E1A.Δ ⊑ Δ := Ext.trans E1B.extA extB

/-! ### the size bounds of the cells of the DP (from `Size/Lattice.lean`) -/

end E1C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1Path` -/

section

/-!
# E1 (layer D): `findPath`

Ids `154 …`: `subC`, `predDom`, `findPath`, and the pair-argument form `findPathP`.
`findPath sa sb c want` = the first state of `latticeStates sa sb` (in DP order) whose `τ`-sum, minus `c`, is dominated by
`want` (`domB`), returning its lattice path.  Cost: the lattice DP plus (number of states) × (a `domB` run, exponential in
the length of the state's sequence plus `|want|`, exactly as in Lean).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1D

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Chars.CT E1A E1B E1C

abbrev size : ℕ := 158

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 158 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h154 : 154 ≤ f := by omega
    simp only [h154, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extC : E1C.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E1C.Δ_lt h; simp [E1C.size] at this; omega)

theorem extB : E1B.Δ ⊑ Δ := Ext.trans E1C.extB extC

theorem extA : E1A.Δ ⊑ Δ := Ext.trans E1C.extA extC

end E1D

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1` -/

section

/-!
# E1: the table `e1Tbl` (ids `128 … 157`) and the `Embeds` statements of the sequence layer

`e1Tbl : ℕ → Option Tm` has the functions of layers A–D of `E1Seq / E1Wit / E1Lat / E1Path`;
`e1Δ = Lib.extend e1Tbl = layerΔ Lib.Δ 128 e1Tbl`.  Every `Runs`/`Embeds` theorem of E1 is stated for an arbitrary
extension `Δ'` of the layer table of the file it lives in; `E1.ext : E1D.Δ ⊑ e1Δ` (and hence, by `Ext.trans`, every
layer's table is contained in `e1Δ` and in any larger assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl …)`, see
`E1.ext_orElse_left`).

| function | id | file | `Runs` lemma (cost) | unary `Embeds` |
|---|---|---|---|---|
| `Seq.typical` | `fTypical = 134` | `E1Seq` | `typical_runs` `110 (n+1)^3` | `embeds_typical`, `embeds_typical_os` (`osCost 3`) |
| `Seq.cut`, `Seq.push` | `130`, `131` (`132`: `foldl` convention) | `E1Seq` | `cut_runs` `60 (n+1)^2`, `push_runs` `80 (n+1)^2` | — |
| `Seq.domB` | `fDomB = 135` (`fDomBP = 136`, pair) | `E1Seq` | `domB_runs` `60·3^(|a|+|b|)` (exponential, as the Lean recursion) | `embeds_domB` |
| `Chars.witnesses` (`wpush`, `witnessesAux`) | `fWitnesses = 141` (`138`, `139`) | `E1Wit` | `witnesses_runs` `150 (n+1)^3` | `embeds_witnesses`, `_os` |
| `Chars.dedupKey`, `cellOf`, `rowCells`, `latticeRows` | `144, 146, 147, 148` | `E1Lat` | `dedupKey_runs`, `cellOf_runs`, `rowCells_runs`, `latRows_runs` | — |
| `Chars.latticeStates` | `fLatticeStates = 150` | `E1Lat` | `latticeStates_runs` | — |
| `CT.ringTypList` | `fRingTypList = 152` (`fRingTypListP = 153`, pair) | `E1Lat` | `ringTypList_runs` `6000 (|a|+1)(|b|+1)(4^(L₁+L₂+1)+1)^2 (2(L₁+L₂)+3)^2`, entries `≤ L₁, L₂` | `embeds_ringTypList` (`ringCost`, `L = maxOf`) |
| `Chars.findPath` | `fFindPath = 156` (`fFindPathP = 157`, 4-tuple) | `E1Path` | `findPath_runs` (lattice DP + `4^(L+1)` many `domB`s) | `embeds_findPath` (`findPathCost`) |
-/

namespace Lax689794Proofs.Fun

namespace E1

theorem e1Tbl_lt {f : ℕ} {b : Tm} (h : e1Tbl f = some b) : f < 158 := by
  by_contra hf
  have : 154 ≤ f := by omega
  simp only [e1Tbl, this, if_true] at h
  have h2 : E1D.Δ f = some b := by
    simp [E1D.Δ, layerΔ, this, h]
  have := E1D.Δ_lt h2
  simp [E1D.size] at this
  omega

/-- every layer table is contained in `e1Δ`. -/
theorem ext : E1D.Δ ⊑ e1Δ := by
  intro f b h
  unfold e1Δ Lib.extend layerΔ
  unfold E1D.Δ layerΔ at h
  by_cases h1 : 154 ≤ f
  · simp only [h1, if_true] at h
    have : 128 ≤ f := by omega
    simp [this, e1Tbl, h1, h]
  · simp only [h1, if_false] at h
    unfold E1C.Δ layerΔ at h
    by_cases h2 : 142 ≤ f
    · simp only [h2, if_true] at h
      have : 128 ≤ f := by omega
      simp [this, e1Tbl, h1, h2, h]
    · simp only [h2, if_false] at h
      unfold E1B.Δ layerΔ at h
      by_cases h3 : 137 ≤ f
      · simp only [h3, if_true] at h
        have : 128 ≤ f := by omega
        simp [this, e1Tbl, h1, h2, h3, h]
      · simp only [h3, if_false] at h
        unfold E1A.Δ layerΔ at h
        by_cases h4 : 128 ≤ f
        · simp only [h4, if_true] at h
          simp [h4, e1Tbl, h1, h2, h3, h]
        · simp only [h4, if_false] at h
          simp [h4, h]

theorem extA : E1A.Δ ⊑ e1Δ := Ext.trans E1D.extA ext

theorem extB : E1B.Δ ⊑ e1Δ := Ext.trans E1D.extB ext

theorem extLib : Lib.Δ ⊑ e1Δ := Lib.ext_extend e1Tbl

/-! ### the statements for the assembled table `e1Δ` (use `Embeds.ext` to pass to a larger table) -/

end E1

end Lax689794Proofs.Fun

end

end SourceModule55

-- Lax689794Proofs.Fun.ToValAlg
section SourceModule60

/-!
# `ToVal` instances for the data types of the algorithm

Types that flow through `tables`, `extract`, `realIntro`, `realJoin`, `niceOf`, `compress`, `NT.addEverywhere`,
`NT.encode`, `improveC`, `decomposeC`, `introPlans`, `joinC`, `ringTypList`, `mergeReal`, `analyze`:

| type | view |
|---|---|
| `CT` (`node S y ks`) | `cons (S) (cons (y) (ks))`, `ks` the ordinary list view |
| `RT` (`node X ks`) | `cons (X) (ks)` |
| `NT` | `leaf = 0`, `intro v c = (1, (v, c))`, `forget v c = (2, (v, c))`, `join a b = (3, (a, b))` (right-nested `cons`) |
| `CNode` | `cons bag junk` |
| `AR` (`run S chain ks`) | `cons S (cons chain ks)` |
| `Cut` | `t1 f = (1, f)`, `t2 f = (2, f)` |
| `WPlan` | `endAt c = (1, c)`, `whole ps = (2, ps)` |
| `Plan` | `att c chain M = (1, (c, (chain, M)))`, `top pre w = (2, (pre, w))` |
| `WithTop ℕ` (`CT.key`) | as `Option ℕ` (`⊤ = 0`, `↑n = (1, n)`) |

Everything else is already an instance of `Prod/List/Option/ℕ/Bool/Finset ℕ`: `LState = List ℕ × List (ℕ × ℕ)`,
`List (List ℕ × Plan × CT)` (`introPlans`), `Option RT`, `Option (List AR)`, lattice paths `List (ℕ × ℕ)`, …
`Adj` (a function) is *not* a value: the machine receives the graph word `x` and reads adjacency off it (`adjOfWord`).

Injectivity of the nested ones is proved by mutual structural recursion.  After each instance a `toVal_*` simp lemma
gives the view in terms of the *ordinary* list/option views (`encCTL ks = toVal ks` etc.).
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## `CT` -/

/-! ## `RT` -/

theorem encRTL_eq : ∀ ks : List RT, encRTL ks = toVal ks
  | [] => rfl
  | k :: ks => by simp only [encRTL, toVal_cons]; rw [encRTL_eq ks]; rfl

@[simp] theorem toVal_rt (X : Finset ℕ) (ks : List RT) :
    toVal (RT.node X ks) = Val.cons (toVal X) (toVal ks) := by
  show encRT _ = _
  simp only [encRT, encRTL_eq]

/-! ## `NT` -/

/-! ## `CNode`, `AR` -/

@[simp] theorem toVal_cnode (b : Finset ℕ) (j : List RT) :
    toVal (CNode.mk b j) = Val.cons (toVal b) (toVal j) := by rfl

theorem encARL_eq : ∀ ks : List AR, encARL ks = toVal ks
  | [] => rfl
  | k :: ks => by simp only [encARL, toVal_cons]; rw [encARL_eq ks]; rfl

@[simp] theorem toVal_ar (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    toVal (AR.run S c ks) = Val.cons (toVal S) (Val.cons (toVal c) (toVal ks)) := by
  show encAR _ = _
  simp only [encAR, encARL_eq]

/-! ## `CT.Cut`, `CT.WPlan`, `CT.Plan` -/

@[simp] theorem toVal_cut_t1 (f : ℕ) : toVal (CT.Cut.t1 f) = Val.cons (.nat 1) (.nat f) := by rfl

@[simp] theorem toVal_cut_t2 (f : ℕ) : toVal (CT.Cut.t2 f) = Val.cons (.nat 2) (.nat f) := by rfl

theorem encWPO_eq : ∀ p : Option CT.WPlan, encWPO p = toVal p
  | none => rfl
  | some _ => rfl

theorem encWPL_eq : ∀ ps : List (Option CT.WPlan), encWPL ps = toVal ps
  | [] => rfl
  | p :: ps => by simp only [encWPL, toVal_cons]; rw [encWPL_eq ps, encWPO_eq]

@[simp] theorem toVal_wp_endAt (c : CT.Cut) : toVal (CT.WPlan.endAt c) = Val.cons (.nat 1) (toVal c) := by rfl

@[simp] theorem toVal_wp_whole (ps : List (Option CT.WPlan)) :
    toVal (CT.WPlan.whole ps) = Val.cons (.nat 2) (toVal ps) := by
  show encWP _ = _
  simp only [encWP, encWPL_eq]

@[simp] theorem toVal_plan_att (c : Option CT.Cut) (ch : List (Finset ℕ)) (M : Finset ℕ) :
    toVal (CT.Plan.att c ch M) = Val.cons (.nat 1) (Val.cons (toVal c) (Val.cons (toVal ch) (toVal M))) := by rfl

@[simp] theorem toVal_plan_top (pre : Option CT.Cut) (w : CT.WPlan) :
    toVal (CT.Plan.top pre w) = Val.cons (.nat 2) (Val.cons (toVal pre) (toVal w)) := by rfl

/-! ## `WithTop ℕ` (the key of `CT.key`) -/

end Lax689794Proofs.Fun

end SourceModule60

-- Lax689794Proofs.Fun.ToValAlgSize
section SourceModule67

/-!
# the size bridge — `sz` and `mx` of the algorithm's data types

* **exact cell counts**: `sz c = c.vsz` (`CT`), `sz t = rvsz t` (`RT`), `sz nt = 4·nt.inner + 1` (`NT`), hence
  `2·nt.size ≤ sz nt + 1` and `sz nt + 3 ≤ 4·nt.size`; `sz w + 3 ≤ 8·CT.wsz w` for region plans;
* **lower bounds** in terms of the node counts (`count c ≤ sz c`, `t.size ≤ sz t`, `nt.size ≤ sz nt`);
* **P1 consequences in cell form** (`Wf.sz_le`, `tables_sz_le`, `sz_tables_le`, `extract_sz_le`);
* **`mx`** (largest natural in the view): `mx c ≤ M ↔ (all vertices ≤ M) ∧ maxEntry ≤ M`, `mx t ≤ M ↔ all vertices ≤ M`,
  and for `NT` the vertices mentioned by `intro`/`forget` plus the constructor tags `≤ 3`.
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## generic -/

/-! ## `CT` -/

/-! ## `RT` -/

/-! ## `NT` -/

/-! ## region plans (`CT.wsz` of P1) -/

theorem sz_plan_att (c : Option CT.Cut) (ch : List (Finset ℕ)) (M : Finset ℕ) :
    sz (CT.Plan.att c ch M) = sz c + sz ch + sz M + 4 := by
  simp only [sz, toVal_plan_att, Val.size]; omega

theorem sz_plan_top (pre : Option CT.Cut) (w : CT.WPlan) :
    sz (CT.Plan.top pre w) = sz pre + sz w + 3 := by
  simp only [sz, toVal_plan_top, Val.size]; omega

theorem sz_cnode (b : Finset ℕ) (j : List RT) : sz (CNode.mk b j) = sz b + sz j + 1 := by
  simp only [sz, toVal_cnode, Val.size]

theorem sz_ar (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    sz (AR.run S c ks) = sz S + (sz c + sz ks + 1) + 1 := by
  simp only [sz, toVal_ar, Val.size]

/-! ## `mx` -/

end Lax689794Proofs.Fun

end SourceModule67

-- Lax689794Proofs.Fun.E5Inst
section SourceModule73

/-! ### `Lax689794Proofs.Fun.E5Util` -/

section

/-!
# generic arithmetic and size lemmas used by the E5 layers

* sums of per-element costs (`sum_map_le_mul`, `sum_map_const`);
* `sz` of `take / drop / filter / map / append / perm` of lists;
* powers `t ^ d` of `t = s + 1` as atoms (`pw_le`).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5

open ToVal

/-! ## sums -/

/-! ## powers of `t = s + 1` -/

theorem le_pw {t : ℕ} (ht : 1 ≤ t) {d : ℕ} (hd : 1 ≤ d) : t ≤ t ^ d := by
  calc t = t ^ 1 := (pow_one t).symm
    _ ≤ t ^ d := Nat.pow_le_pow_right ht hd

/-! ## sizes of list operations -/

theorem sz_mem_lt {α : Type} [ToVal α] {a : α} {l : List α} (h : a ∈ l) : sz a + 2 ≤ sz l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [sz_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have := sz_pos l; omega
    · have := ih h; have := sz_pos b; omega

theorem card_le_sz (S : Finset ℕ) : S.card ≤ sz S := by rw [sz_finset]; omega

/-! ## `typical` does not lengthen -/

theorem typical_length_le_aux (t : List ℕ) : ∀ (a : List ℕ),
    (a.foldl Lax689794Proofs.Seq.push t).length ≤ t.length + a.length
  | [] => by simp
  | y :: a => by
    have h := typical_length_le_aux (Lax689794Proofs.Seq.push t y) a
    have h2 : (Lax689794Proofs.Seq.push t y).length ≤ t.length + 1 := by
      simp only [Lax689794Proofs.Seq.push, List.length_append, List.length_singleton]
      have := E1A.length_cut_le t y; omega
    simp only [List.foldl_cons, List.length_cons]; omega

theorem typical_length_le (a : List ℕ) : (Lax689794Proofs.Seq.typical a).length ≤ a.length := by
  have := typical_length_le_aux [] a
  simpa [Lax689794Proofs.Seq.typical] using this

/-! ## reaching the library / E1 from an extension of `e1Δ` -/

section plumbing

variable {Δ : ℕ → Option Tm}

theorem lib_of (hE : E1.e1Δ ⊑ Δ) : Lib.Δ ⊑ Δ := Ext.trans E1.extLib hE

theorem l1 (hE : E1.e1Δ ⊑ Δ) : Lib1.Δ ⊑ Δ := Ext.trans Lib.ext1 (lib_of hE)

theorem l3 (hE : E1.e1Δ ⊑ Δ) : Lib3.Δ ⊑ Δ := Ext.trans Lib.ext3 (lib_of hE)

theorem l4 (hE : E1.e1Δ ⊑ Δ) : Lib4.Δ ⊑ Δ := Ext.trans Lib.ext4 (lib_of hE)

theorem eA (hE : E1.e1Δ ⊑ Δ) : E1A.Δ ⊑ Δ := Ext.trans E1.extA hE

theorem eB (hE : E1.e1Δ ⊑ Δ) : E1B.Δ ⊑ Δ := Ext.trans E1.extB hE

end plumbing

/-- every id of `e1Δ` is `< 158` -/
theorem e1Δ_lt {f : ℕ} {b : Tm} (h : E1.e1Δ f = some b) : f < 158 := by
  unfold E1.e1Δ Lib.extend layerΔ at h
  by_cases h1 : 128 ≤ f
  · simp only [h1, if_true] at h; exact E1.e1Tbl_lt h
  · have := h1
    omega

theorem lt_of_bnd {B s N : ℕ} (hB : 3000 + 400 * (s + 1) < B) (hN : N ≤ 3000) : N < B := by omega

end E5

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5Ext` -/

/-!
# the external functions E5 calls, as hypotheses

`E5` embeds `analyze … realJoin`; these call functions owned by other work packages:

| function | owner | id | shape of the hypothesis |
|---|---|---|---|
| `CT.norm` | E2 | `166` (`E5.idNorm`) | `Ext5.norm` : `Runs` for `sz c ≤ s`, cost `cNorm s`, plus `sz (norm c) ≤ sz c` |
| `decide (CT.key S a ≤ CT.key S b)` | E2 | `162` (`E5.idKeyLe`) | `Ext5.keyLe` |
| `CT.domCB` | E2 | `181` (`E5.idDomC`) | `Ext5.domC` (precondition `Ext5.PD`) |
| `CT.joinC` | E2 | `177` (`E5.idJoinC`) | `ExtJ` (precondition `PJ`, cost `cJ`) |
| `CT.introPlans` | E3 | passed at run time (first argument of `realIntro`) | `ExtIP` (precondition `PIP`, cost `cIP`) |

The E2 ids are those of the docstring table of `Fun/E2Defs.lean` (contract: the assembler must use them, or re-point
`E5.idNorm …`).  Every hypothesis has the same shape as the corresponding `E2`/`E3` theorem
(`E2.norm_runs`, `E2.keyLe_runs`, …): *for every `B` above the cost, the function runs within the cost*.  The cost functions
are abstract (`ℕ → ℕ` in the size bound `s`), so nothing here depends on the constants of E2/E3.
-/

/-! ### `Lax689794Proofs.Fun.E5A` -/

section

/-!
# E5 (layer A): small helpers, `AR.char`, `AR.toRT`, `RT.prof`, `RT.char`

Ids `448 …`:

| id | function | arguments |
|---|---|---|
| 448 `fNthD` | `List.getD` | `[xs, i, d]` |
| 449 `fCards` | `ns.map (·.bag.card)` | `[ns]` |
| 450 `fCharAR` | `AR.char` | `[r]` |
| 451 `fCharARL` | `AR.charL` | `[ks]` |
| 452 `fChainToRT` | `AR.chainToRT` | `[ns, ks]` |
| 453 `fToRT` | `AR.toRT` | `[r]` |
| 454 `fToRTL` | `AR.toRTL` | `[ks]` |
| 455 `fProf` | `RT.prof B t` | `[B, t]` |
| 456 `fProfL` | `RT.profL B ks` | `[B, ks]` |
| 457 `fChar` | `RT.char B t` (calls `norm`, id `E5.idNorm`) | `[B, t]` |

Cost shape: every function has cost `κ · (#nodes) · (s+1)^d` where `s` bounds the sizes of the arguments.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5A

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5

/-! ## the terms -/

abbrev size : ℕ := 458

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 458 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h448 : 448 ≤ f := by omega
    simp only [h448, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := e1Δ_lt h; omega)

theorem Δ_nthD : Δ fNthD = some nthDTm := by simp [Δ, layerΔ_ge tbl (show 448 ≤ fNthD by decide)]; rfl

theorem Δ_cards : Δ fCards = some cardsTm := by simp [Δ, layerΔ_ge tbl (show 448 ≤ fCards by decide)]; rfl

/-! ## counting runs of an analysis -/

theorem sz_c_lt (S : Finset ℕ) (c : List CNode) (ks : List AR) : sz c < sz (AR.run S c ks) := by
  rw [sz_ar]; have := sz_pos S; have := sz_pos ks; omega

theorem sz_ks_lt (S : Finset ℕ) (c : List CNode) (ks : List AR) : sz ks < sz (AR.run S c ks) := by
  rw [sz_ar]; have := sz_pos S; have := sz_pos c; omega

/-- the number of nodes of a chain is at most its cell count (`2 |ns| + 1 ≤ sz ns`). -/
theorem sz_chain_ge : ∀ ns : List CNode, 4 * ns.length + 1 ≤ sz ns
  | [] => by simp
  | n :: ns => by
    have := sz_chain_ge ns
    obtain ⟨b, j⟩ := n
    rw [sz_cons, sz_cnode]
    have := sz_pos b; have := sz_pos j
    simp only [List.length_cons]; omega

/-! ## the lemmas -/

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem nthD_runs {α : Type} [ToVal α] (hB : 1 < B) (xs : List α) (i : ℕ) (d : α) :
    Runs Δ' B fNthD [toVal xs, toVal i, toVal d] (toVal (xs.getD i d)) (16 * xs.length + 12) := by
  induction xs generalizing i with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_nthD) ?_
    simp only [List.getD_nil]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons x xs ih =>
    refine Runs.mk (hΔ _ _ Δ_nthD) ?_
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.fst; apply EvLe.var; rfl)
      · simp only [List.length_cons]; omega
    | succ i =>
      have h1 := ih i
      simp only [List.getD_cons_succ]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply Runs.evle ?hargs18140_15 ?hrun18140_15; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.sub);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.lit);
         (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
         (on_goal 11 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp only [List.length_cons]; omega

theorem cards_runs (ns : List CNode) (hB : 8 * sz ns + 20 < B) :
    Runs Δ' B fCards [toVal ns] (toVal (ns.map (fun n => n.bag.card))) (20 * sz ns + 8) := by
  induction ns with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_cards) ?_
    simp only [List.map_nil]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons n ns ih =>
    obtain ⟨b, j⟩ := n
    have hs : sz (CNode.mk b j :: ns) = sz b + sz j + 1 + sz ns + 1 := by rw [sz_cons, sz_cnode]
    have hb := card_le_sz b
    have h1 := Lib4.card_runs (l4 (Ext.trans extE1 hΔ)) B b (by omega)
    have h2 := ih (by omega)
    refine Runs.mk (hΔ _ _ Δ_cards) ?_
    simp only [List.map_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle ?hargs18857_7 ?hrun18857_7; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => assumption); apply Runs.evle ?hargs18857_15 ?hrun18857_15;
       (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.snd);
       (on_goal 2 => apply EvLe.var); (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · have := sz_pos j; rw [hs]; omega

end proofs

end E5A

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5B` -/

section

/-!
# E5 (layer B): `sortAR`, `analyzeNode`, `analyze`

Ids `460 …`:

| id | function | arguments |
|---|---|---|
| 460 `fKeyLeAR` | `decide (key S a.char ≤ key S b.char)` (comparison of `sortAR`) | `[S, a, b]` |
| 461 `fSortAR` | `sortAR` | `[S, ks]` |
| 462 `fPruned` | the predicate `p.2.isLeaf && decide (p.2.S ⊆ S)` | `[S, p]` |
| 463 `fNotPruned` | its negation | `[S, p]` |
| 464 `fFstP` / 465 `fSndP` | `p.1` / `p.2` (`map` callees) | `[_, p]` |
| 466 `fAnalyzeNode` | `analyzeNode` | `[Bd, X, kids]` |
| 467 `fAnalyze` | `analyze` | `[Bd, t]` |
| 468 `fAnalyzeL` | `analyzeL` | `[Bd, ks]` |

The recursion of `analyze` is charged per node: `Runs … fAnalyze … (cA E s · t.size)`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5B

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A

abbrev size : ℕ := 469

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 469 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h460 : 460 ≤ f := by omega
    simp only [h460, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extA : E5A.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E5A.Δ_lt h; simp [E5A.size] at this; omega)

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.trans E5A.extE1 extA

/-! ## sizes -/

/-! ## the comparison and the sort -/

end E5B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5C1` -/

section

/-!
# E5 (layer C1): chain surgery — `dupAfter`, `cutAt`, `addV`, `addJunk`, `branchRT`

Ids `470 …`:

| id | function | arguments |
|---|---|---|
| 470 `fDupAfter` | `dupAfter` | `[i, ns]` |
| 471 `fCutAt` | `cutAt` | `[y, w, c, ns]` |
| 472 `fInRng` | `decide (s ≤ i) && e.elim true (fun e => decide (i ≤ e))` | `[s, e, i]` |
| 473 `fAddVAux` | `addV` with a running index (`addVL`) | `[v, s, e, i, ns]` |
| 474 `fAddV` | `addV` | `[v, s, e, ns]` |
| 475 `fAddJunkAux` | `addJunk` with a running index (`addJunkL`) | `[x, br, i, ns]` |
| 476 `fAddJunk` | `addJunk` | `[x, br, ns]` |
| 477 `fBranchRT` | `branchRT` | `[v, chain, M]` |
| 478 `fNxt` | `l.getD (f + 1) 0`, computed by `drop` (no arithmetic on `f`) | `[f, l]` |

The Lean `mapIdx` is replaced by the recursion with a running index (`addVL`, `addJunkL`; `addV_eq`, `addJunk_eq`).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5C1

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A

/-! ## the Lean side: `addV`, `addJunk` with a running index -/

/-- the test of `addV` -/
abbrev inRng (s : ℕ) (e : Option ℕ) (i : ℕ) : Bool := decide (s ≤ i) && e.elim true (fun e => decide (i ≤ e))

def addVL (v s : ℕ) (e : Option ℕ) : ℕ → List CNode → List CNode
  | _, [] => []
  | i, n :: ns => (if inRng s e i then (⟨insert v n.bag, n.junk⟩ : CNode) else n) :: addVL v s e (i + 1) ns

def addJunkL (x : ℕ) (br : RT) : ℕ → List CNode → List CNode
  | _, [] => []
  | i, n :: ns => (if i = x then (⟨n.bag, n.junk ++ [br]⟩ : CNode) else n) :: addJunkL x br (i + 1) ns

theorem mapIdx_addVL (v s : ℕ) (e : Option ℕ) : ∀ (ns : List CNode) (i : ℕ),
    ns.mapIdx (fun j n => if inRng s e (i + j) then (⟨insert v n.bag, n.junk⟩ : CNode) else n) = addVL v s e i ns
  | [], i => by simp [addVL]
  | n :: ns, i => by
    rw [List.mapIdx_cons, addVL]
    simp only [Nat.add_zero]
    congr 1
    have := mapIdx_addVL v s e ns (i + 1)
    rw [← this]
    congr 1
    funext j m
    rw [show i + (j + 1) = i + 1 + j by omega]

theorem addV_eq (v s : ℕ) (e : Option ℕ) (ns : List CNode) : addV v s e ns = addVL v s e 0 ns := by
  have := mapIdx_addVL v s e ns 0
  simp only [Nat.zero_add] at this
  exact this

theorem mapIdx_addJunkL (x : ℕ) (br : RT) : ∀ (ns : List CNode) (i : ℕ),
    ns.mapIdx (fun j n => if i + j = x then (⟨n.bag, n.junk ++ [br]⟩ : CNode) else n) = addJunkL x br i ns
  | [], i => by simp [addJunkL]
  | n :: ns, i => by
    rw [List.mapIdx_cons, addJunkL]
    simp only [Nat.add_zero]
    congr 1
    have := mapIdx_addJunkL x br ns (i + 1)
    rw [← this]
    congr 1
    funext j m
    rw [show i + (j + 1) = i + 1 + j by omega]

theorem addJunk_eq (x : ℕ) (br : RT) (ns : List CNode) : addJunk x br ns = addJunkL x br 0 ns := by
  have := mapIdx_addJunkL x br ns 0
  simp only [Nat.zero_add] at this
  exact this

/-! ## the terms -/

abbrev size : ℕ := 479

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 479 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h470 : 470 ≤ f := by omega
    simp only [h470, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extB : E5B.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E5B.Δ_lt h; simp [E5B.size] at this; omega)

theorem extA : E5A.Δ ⊑ Δ := Ext.trans E5B.extA extB

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.trans E5B.extE1 extB

theorem Δ_dupAfter : Δ fDupAfter = some dupAfterTm := by
  simp [Δ, layerΔ_ge tbl (show 470 ≤ fDupAfter by decide)]; rfl

theorem Δ_cutAt : Δ fCutAt = some cutAtTm := by
  simp [Δ, layerΔ_ge tbl (show 470 ≤ fCutAt by decide)]; rfl

theorem Δ_inRng : Δ fInRng = some inRngTm := by
  simp [Δ, layerΔ_ge tbl (show 470 ≤ fInRng by decide)]; rfl

theorem Δ_addVAux : Δ fAddVAux = some addVAuxTm := by
  simp [Δ, layerΔ_ge tbl (show 470 ≤ fAddVAux by decide)]; rfl

theorem Δ_addV : Δ fAddV = some addVTm := by
  simp [Δ, layerΔ_ge tbl (show 470 ≤ fAddV by decide)]; rfl

theorem Δ_addJunkAux : Δ fAddJunkAux = some addJunkAuxTm := by
  simp [Δ, layerΔ_ge tbl (show 470 ≤ fAddJunkAux by decide)]; rfl

theorem Δ_addJunk : Δ fAddJunk = some addJunkTm := by
  simp [Δ, layerΔ_ge tbl (show 470 ≤ fAddJunk by decide)]; rfl

theorem Δ_branchRT : Δ fBranchRT = some branchRTTm := by
  simp [Δ, layerΔ_ge tbl (show 470 ≤ fBranchRT by decide)]; rfl

theorem Δ_nxt : Δ fNxt = some nxtTm := by
  simp [Δ, layerΔ_ge tbl (show 470 ≤ fNxt by decide)]; rfl

/-! ## sizes -/

theorem sz_dupAfter_le (i : ℕ) (ns : List CNode) : sz (dupAfter i ns) ≤ 2 * sz ns + 3 := by
  unfold dupAfter
  split
  · omega
  · rename_i n hn
    obtain ⟨b, j⟩ := n
    have hmem : (CNode.mk b j) ∈ ns := List.mem_of_getElem? hn
    have h1 := sz_mem_lt hmem
    have h2 := sz_append (ns.take (i + 1)) [CNode.mk b []]
    have h3 := sz_append (ns.take (i + 1) ++ [CNode.mk b []]) (ns.drop (i + 1))
    have h4 := sz_append (ns.take (i + 1)) (ns.drop (i + 1))
    rw [List.take_append_drop] at h4
    have h6 : sz [CNode.mk b []] = sz b + 4 := by
      simp only [sz_cons, sz_cnode]; have : sz ([] : List RT) = 1 := rfl; have : sz ([] : List CNode) = 1 := rfl; omega
    rw [sz_cnode] at h1
    dsimp only
    omega

theorem sz_cutAt_le (y w : List ℕ) (c : CT.Cut) (ns : List CNode) : sz (cutAt y w c ns).1 ≤ 2 * sz ns + 3 := by
  cases c with
  | t1 f => simp only [cutAt]; exact sz_dupAfter_le _ _
  | t2 f => simp only [cutAt]; omega

/-! ## the lemmas -/

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem nthD_in_runs {α : Type} [ToVal α] (hB : 1 < B) (xs : List α) (i : ℕ) (d : Val) (hi : i < xs.length) :
    Runs Δ' B fNthD [toVal xs, toVal i, d] (toVal xs[i]) (16 * i + 12) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hΔA : E5A.Δ ⊑ Δ' := Ext.trans extA hΔ
    refine Runs.mk (hΔA _ _ E5A.Δ_nthD) ?_
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.fst; apply EvLe.var; rfl)
      · omega
    | succ i =>
      have h1 := ih i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply Runs.evle ?hargs60256_15 ?hrun60256_15; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.sub);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.lit);
         (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
         (on_goal 11 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · omega

theorem dupAfter_runs (i : ℕ) (ns : List CNode) (hB : 1000 + 100 * (sz ns + 1) < B) :
    Runs Δ' B fDupAfter [toVal i, toVal ns] (toVal (dupAfter i ns)) (40 * sz ns + 100) := by
  have hE1 := Ext.trans extE1 hΔ
  have hlen := length_le_sz ns
  have hc := sz_chain_ge ns
  have h1 := Lib1.length_runs (l1 hE1) B ns (by omega)
  by_cases hi : i < ns.length
  · have hn := nthD_in_runs hΔ B (by omega) ns i (Val.nat 0) hi
    have h2 := Lib1.take_runs (l1 hE1) B (i + 1) ns (by omega)
    have h3 := Lib1.drop_runs (l1 hE1) B (i + 1) ns (by omega)
    have hd : dupAfter i ns = ns.take (i + 1) ++ [(⟨(ns[i]).bag, []⟩ : CNode)] ++ ns.drop (i + 1) := by
      simp only [dupAfter, List.getElem?_eq_getElem hi]
    have h4 := Lib1.append_runs (l1 hE1) B (ns.take (i + 1)) [(⟨(ns[i]).bag, []⟩ : CNode)]
    have h5 := Lib1.append_runs (l1 hE1) B (ns.take (i + 1) ++ [(⟨(ns[i]).bag, []⟩ : CNode)]) (ns.drop (i + 1))
    have hm1 : min (i + 1) ns.length ≤ ns.length := min_le_right _ _
    have hm2 : (ns.take (i + 1)).length ≤ ns.length := by simp
    refine Runs.mk (hΔ _ _ Δ_dupAfter) ?_
    rw [hd]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.lt; apply EvLe.var;
       (on_goal 2 => apply Runs.evle ?hargs61418_3 ?hrun61418_3);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption); rfl; rfl;
       simp [ * ]; apply Runs.evle ?hargs61418_12 ?hrun61418_12; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs61418_14 ?hrun61418_14);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle ?hargs61418_16 ?hrun61418_16);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.add);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => apply EvLe.lit);
       (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.var);
       (on_goal 14 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => omega);
       (on_goal 6 => rfl); (on_goal 6 => omega); (on_goal 6 => rfl); (on_goal 6 => rfl);
       (on_goal 6 => assumption); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.cons);
       (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply Runs.evle ?hargs61418_35 ?hrun61418_35);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
       (on_goal 11 => exact EvLL.nil); (on_goal 7 => rfl); (on_goal 7 => rfl);
       (on_goal 7 => omega); (on_goal 7 => rfl); (on_goal 7 => assumption);
       (on_goal 4 => apply EvLe.lit); (on_goal 7 => apply EvLe.lit);
       (on_goal 10 => exact EvLL.nil); (on_goal 4 => omega); (on_goal 4 => rfl);
       (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs61418_57 ?hrun61418_57);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.add);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.lit);
       (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
       (on_goal 12 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => omega);
       (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · simp only [List.length_append, List.length_singleton] at *
      omega
  · have hd : dupAfter i ns = ns := by
      simp only [dupAfter, List.getElem?_eq_none (by omega : ns.length ≤ i)]
    refine Runs.mk (hΔ _ _ Δ_dupAfter) ?_
    rw [hd]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.var;
       (on_goal 2 => apply Runs.evle ?hargs61698_3 ?hrun61698_3);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption); rfl; rfl;
       simp [ * ]; apply EvLe.var; rfl)
    · omega

omit hΔ in
theorem getD_succ_eq (l : List ℕ) (f : ℕ) :
    l.getD (f + 1) 0 = (match l.drop f with | [] => 0 | [_] => 0 | _ :: y :: _ => y) := by
  rw [← show (l.drop f).getD 1 0 = l.getD (f + 1) 0 by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]]
  rcases l.drop f with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> simp

theorem nxt_runs (f : ℕ) (l : List ℕ) (hB : 1 < B) :
    Runs Δ' B fNxt [toVal f, toVal l] (toVal (l.getD (f + 1) 0)) (20 * l.length + 30) := by
  have hE1 := Ext.trans extE1 hΔ
  have h1 := Lib1.drop_runs (l1 hE1) B f l hB
  have hm : min f l.length ≤ l.length := min_le_right _ _
  rw [getD_succ_eq]
  refine Runs.mk (hΔ _ _ Δ_nxt) ?_
  rcases hd : l.drop f with _ | ⟨x, _ | ⟨y, r⟩⟩
  · rw [hd] at h1
    simp only []
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs62506_1 ?hrun62506_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT; apply EvLe.isNatT;
       apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · omega
  · rw [hd] at h1
    simp only []
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs62582_1 ?hrun62582_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF; apply EvLe.isNatF;
       apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.snd;
       apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · omega
  · rw [hd] at h1
    simp only []
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs62658_1 ?hrun62658_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF; apply EvLe.isNatF;
       apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.snd;
       apply EvLe.var; rfl; rfl; rfl; apply EvLe.fst; apply EvLe.snd; apply EvLe.var; rfl)
    · omega

theorem cutAt_runs (y w : List ℕ) (c : CT.Cut) (ns : List CNode) (s : ℕ) (hy : y.length ≤ s) (hw : w.length ≤ s)
    (hns : sz ns ≤ s) (hB : 1000 + 100 * (2 * s + 1) < B) :
    Runs Δ' B fCutAt [toVal y, toVal w, toVal c, toVal ns] (toVal (cutAt y w c ns)) (100 * s + 400) := by
  have hE1 := Ext.trans extE1 hΔ
  have hΔA : E5A.Δ ⊑ Δ' := Ext.trans extA hΔ
  have hB1 : 1 < B := by omega
  have hkd : fDupAfter < B := by show 470 < B; omega
  have hkn : fNxt < B := by show 478 < B; omega
  cases c with
  | t1 f =>
    have hw1 := E5A.nthD_runs hΔA B hB1 w f 0
    have hd := dupAfter_runs hΔ B (w.getD f 0) ns (by omega)
    refine Runs.mk (hΔ _ _ Δ_cutAt) ?_
    simp only [cutAt, toVal_pair, toVal_cut_t1]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; simp; apply EvLe.letE;
       apply Runs.evle ?hargs63431_11 ?hrun63431_11; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
       (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.cons;
       apply Runs.evle ?hargs63431_26 ?hrun63431_26; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption); apply EvLe.var; rfl)
    · have := length_le_sz ns
      omega
  | t2 f =>
    have hy1 := E5A.nthD_runs hΔA B hB1 y f 0
    have hy2 := nxt_runs hΔ B f y hB1
    have hw1 := E5A.nthD_runs hΔA B hB1 w f 0
    have hw2 := nxt_runs hΔ B f w hB1
    refine Runs.mk (hΔ _ _ Δ_cutAt) ?_
    simp only [cutAt, toVal_pair, toVal_cut_t2]
    by_cases hlt : y.getD f 0 < y.getD (f + 1) 0
    · simp only [hlt, if_true]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.cons;
         apply EvLe.var; (on_goal 2 => apply EvLe.iteT); (on_goal 2 => apply EvLe.lt);
         (on_goal 2 => apply Runs.evle ?hargs63859_14 ?hrun63859_14);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.lit); (on_goal 9 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl);
         (on_goal 4 => assumption);
         (on_goal 2 => apply Runs.evle ?hargs63859_28 ?hrun63859_28);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => rfl);
         (on_goal 2 => simp_all); (on_goal 2 => apply Runs.evle ?hargs63859_40 ?hrun63859_40);
         (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.lit); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => assumption); rfl)
      · omega
    · simp only [hlt, if_false]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.cons;
         apply EvLe.var; (on_goal 2 => apply EvLe.iteF); (on_goal 2 => apply EvLe.lt);
         (on_goal 2 => apply Runs.evle ?hargs63938_14 ?hrun63938_14);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.lit); (on_goal 9 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl);
         (on_goal 4 => assumption);
         (on_goal 2 => apply Runs.evle ?hargs63938_28 ?hrun63938_28);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => rfl);
         (on_goal 2 => simp_all); (on_goal 2 => apply EvLe.sub);
         (on_goal 2 => apply Runs.evle ?hargs63938_41 ?hrun63938_41);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => apply EvLe.lit); rfl;
         omega; rfl; rfl)
      · omega

theorem inRng_runs (s : ℕ) (e : Option ℕ) (i : ℕ) (hB : 1 < B) :
    Runs Δ' B fInRng [toVal s, toVal e, toVal i] (toVal (inRng s e i)) 20 := by
  refine Runs.mk (hΔ _ _ Δ_inRng) ?_
  cases e with
  | none =>
    by_cases h1 : s ≤ i
    · have : inRng s none i = true := by simp [inRng, h1]
      rw [this]
      have h1' : ¬ i < s := by omega
      apply EvLe.mono
      · (apply EvLe.mul; apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var);
         (on_goal 11 => apply EvLe.iteT); (on_goal 11 => apply EvLe.isNatT);
         (on_goal 11 => apply EvLe.var); (on_goal 11 => rfl); (on_goal 11 => rfl);
         (on_goal 11 => simp); (on_goal 11 => apply EvLe.lit); omega; rfl; rfl; rfl; rfl; rfl;
         omega; rfl; omega; simp [ * ])
        all_goals (first | omega | (simp [h1']; done) | (simp [h1']; omega))
      · omega
    · have : inRng s none i = false := by simp [inRng, h1]
      rw [this]
      have h1' : i < s := by omega
      apply EvLe.mono
      · (apply EvLe.mul; apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var);
         (on_goal 11 => apply EvLe.iteT); (on_goal 11 => apply EvLe.isNatT);
         (on_goal 11 => apply EvLe.var); (on_goal 11 => rfl); (on_goal 11 => rfl);
         (on_goal 11 => simp); (on_goal 11 => apply EvLe.lit); omega; rfl; rfl; rfl; rfl; rfl;
         omega; rfl; omega; simp [ * ])
        all_goals (first | omega | (simp [h1']; done) | (simp [h1']; omega))
      · omega
  | some e0 =>
    by_cases h1 : s ≤ i <;> by_cases h2 : i ≤ e0
    · have : inRng s (some e0) i = true := by simp [inRng, h1, h2]
      rw [this]
      have h1' : ¬ i < s := by omega
      have h2' : ¬ e0 < i := by omega
      apply EvLe.mono
      · (apply EvLe.mul; apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var);
         (on_goal 11 => apply EvLe.iteF); (on_goal 11 => apply EvLe.isNatF);
         (on_goal 11 => apply EvLe.var); (on_goal 11 => rfl); (on_goal 11 => rfl);
         (on_goal 11 => rfl); (on_goal 11 => apply EvLe.sub); (on_goal 11 => apply EvLe.lit);
         (on_goal 13 => apply EvLe.lt); (on_goal 13 => apply EvLe.snd);
         (on_goal 13 => apply EvLe.var); (on_goal 15 => apply EvLe.var); omega; rfl; rfl; rfl;
         rfl; rfl; omega; rfl; rfl; rfl; rfl; rfl; simp [ * ]; simp [ * ])
        all_goals (first | omega | (simp [h1', h2']; done) | (simp [h1', h2']; omega))
      · omega
    · have : inRng s (some e0) i = false := by simp [inRng, h1, h2]
      rw [this]
      have h1' : ¬ i < s := by omega
      have h2' : e0 < i := by omega
      apply EvLe.mono
      · (apply EvLe.mul; apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var);
         (on_goal 11 => apply EvLe.iteF); (on_goal 11 => apply EvLe.isNatF);
         (on_goal 11 => apply EvLe.var); (on_goal 11 => rfl); (on_goal 11 => rfl);
         (on_goal 11 => rfl); (on_goal 11 => apply EvLe.sub); (on_goal 11 => apply EvLe.lit);
         (on_goal 13 => apply EvLe.lt); (on_goal 13 => apply EvLe.snd);
         (on_goal 13 => apply EvLe.var); (on_goal 15 => apply EvLe.var); omega; rfl; rfl; rfl;
         rfl; rfl; omega; rfl; rfl; rfl; rfl; rfl; (on_goal 2 => simp [ * ]))
        all_goals (first | omega | (simp [h1', h2']; done) | (simp [h1', h2']; omega))
      · omega
    · have : inRng s (some e0) i = false := by simp [inRng, h1, h2]
      rw [this]
      have h1' : i < s := by omega
      have h2' : ¬ e0 < i := by omega
      apply EvLe.mono
      · (apply EvLe.mul; apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var);
         (on_goal 11 => apply EvLe.iteF); (on_goal 11 => apply EvLe.isNatF);
         (on_goal 11 => apply EvLe.var); (on_goal 11 => rfl); (on_goal 11 => rfl);
         (on_goal 11 => rfl); (on_goal 11 => apply EvLe.sub); (on_goal 11 => apply EvLe.lit);
         (on_goal 13 => apply EvLe.lt); (on_goal 13 => apply EvLe.snd);
         (on_goal 13 => apply EvLe.var); (on_goal 15 => apply EvLe.var); omega; rfl; rfl; rfl;
         rfl; rfl; omega; rfl; rfl; rfl; rfl; rfl; (on_goal 2 => simp [ * ]))
        all_goals (first | omega | (simp [h1', h2']; done) | (simp [h1', h2']; omega))
      · omega
    · have : inRng s (some e0) i = false := by simp [inRng, h1, h2]
      rw [this]
      have h1' : i < s := by omega
      have h2' : e0 < i := by omega
      apply EvLe.mono
      · (apply EvLe.mul; apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var);
         (on_goal 11 => apply EvLe.iteF); (on_goal 11 => apply EvLe.isNatF);
         (on_goal 11 => apply EvLe.var); (on_goal 11 => rfl); (on_goal 11 => rfl);
         (on_goal 11 => rfl); (on_goal 11 => apply EvLe.sub); (on_goal 11 => apply EvLe.lit);
         (on_goal 13 => apply EvLe.lt); (on_goal 13 => apply EvLe.snd);
         (on_goal 13 => apply EvLe.var); (on_goal 15 => apply EvLe.var); omega; rfl; rfl; rfl;
         rfl; rfl; omega; rfl; rfl; rfl; rfl; rfl; (on_goal 2 => simp [ * ]))
        all_goals (first | omega | (simp [h1', h2']; done) | (simp [h1', h2']; omega))
      · omega

theorem addVAux_runs (v s : ℕ) (e : Option ℕ) : ∀ (ns : List CNode) (i : ℕ), i + sz ns + 1000 < B →
    Runs Δ' B fAddVAux [toVal v, toVal s, toVal e, toVal i, toVal ns] (toVal (addVL v s e i ns)) (80 * sz ns + 8)
  | [], i, hB => by
    refine Runs.mk (hΔ _ _ Δ_addVAux) ?_
    simp only [addVL]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | n :: ns, i, hB => by
    obtain ⟨b, j⟩ := n
    have hE1 := Ext.trans extE1 hΔ
    have hs : sz (CNode.mk b j :: ns) = sz b + sz j + 1 + sz ns + 1 := by rw [sz_cons, sz_cnode]
    have hc1 := card_le_sz b
    have hb1 := sz_pos j
    have hin := inRng_runs hΔ B s e i (by omega)
    have hi2 := Lib3.insert_runs (l3 hE1) B v b
    have ih := addVAux_runs v s e ns (i + 1) (by omega)
    have hk : fInRng < B := by show 472 < B; omega
    have hk2 : fAddVAux < B := by show 473 < B; omega
    refine Runs.mk (hΔ _ _ Δ_addVAux) ?_
    simp only [toVal_cons, toVal_cnode]
    by_cases hc : inRng s e i = true
    · simp only [hc] at hin
      simp only [addVL, hc, if_true, toVal_cons, toVal_cnode]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
         apply EvLe.iteT; apply Runs.evle ?hargs66993_8 ?hrun66993_8;
         (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.cons;
         apply Runs.evle ?hargs66993_22 ?hrun66993_22; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption); apply EvLe.snd; apply EvLe.fst;
         apply EvLe.var; (on_goal 4 => apply Runs.evle ?hargs66993_36 ?hrun66993_36);
         (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
         (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.add);
         (on_goal 8 => apply EvLe.var); (on_goal 9 => apply EvLe.lit);
         (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.snd);
         (on_goal 15 => apply EvLe.var); (on_goal 17 => exact EvLL.nil); (on_goal 5 => rfl);
         (on_goal 5 => rfl); (on_goal 5 => rfl); (on_goal 5 => rfl); (on_goal 5 => omega);
         (on_goal 5 => rfl); (on_goal 5 => omega); (on_goal 5 => rfl); (on_goal 5 => rfl);
         (on_goal 5 => assumption); rfl)
      · have hsb := sz_finset b
        omega
    · simp only [Bool.not_eq_true] at hc
      simp only [hc] at hin
      simp only [addVL, hc, Bool.false_eq_true, if_false, toVal_cons, toVal_cnode]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
         apply EvLe.iteF; apply Runs.evle ?hargs67224_8 ?hrun67224_8;
         (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply Runs.evle ?hargs67224_23 ?hrun67224_23);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.add);
         (on_goal 7 => apply EvLe.var); (on_goal 8 => apply EvLe.lit);
         (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.snd);
         (on_goal 14 => apply EvLe.var); (on_goal 16 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => omega);
         (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl);
         (on_goal 4 => assumption); rfl)
      · omega

theorem addV_runs (v s : ℕ) (e : Option ℕ) (ns : List CNode) (hB : sz ns + 1000 < B) :
    Runs Δ' B fAddV [toVal v, toVal s, toVal e, toVal ns] (toVal (addV v s e ns)) (80 * sz ns + 20) := by
  have h1 := addVAux_runs hΔ B v s e ns 0 (by omega)
  have hk : fAddVAux < B := by show 473 < B; omega
  refine Runs.mk (hΔ _ _ Δ_addV) ?_
  rw [addV_eq]
  apply EvLe.mono
  · (apply Runs.evle ?hargs67619_0 ?hrun67619_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.lit);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

theorem addJunkAux_runs (x : ℕ) (br : RT) : ∀ (ns : List CNode) (i : ℕ), i + sz ns + 1000 < B →
    Runs Δ' B fAddJunkAux [toVal x, toVal br, toVal i, toVal ns] (toVal (addJunkL x br i ns)) (60 * sz ns + 8)
  | [], i, hB => by
    refine Runs.mk (hΔ _ _ Δ_addJunkAux) ?_
    simp only [addJunkL]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | n :: ns, i, hB => by
    obtain ⟨b, j⟩ := n
    have hE1 := Ext.trans extE1 hΔ
    have hs : sz (CNode.mk b j :: ns) = sz b + sz j + 1 + sz ns + 1 := by rw [sz_cons, sz_cnode]
    have hb1 := sz_pos b
    have hj1 := length_le_sz j
    have ih := addJunkAux_runs x br ns (i + 1) (by omega)
    have hk2 : fAddJunkAux < B := by show 475 < B; omega
    refine Runs.mk (hΔ _ _ Δ_addJunkAux) ?_
    simp only [toVal_cons, toVal_cnode]
    by_cases hix : i = x
    · have ha := Lib1.append_runs (l1 hE1) B j [br]
      simp only [addJunkL, hix, if_true, toVal_cons, toVal_cnode]
      subst hix
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
         apply EvLe.iteT; apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl;
         rfl; rfl; simp; apply EvLe.cons; apply EvLe.fst; apply EvLe.fst; apply EvLe.var;
         (on_goal 4 => apply Runs.evle ?hargs68610_19 ?hrun68610_19);
         (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
         (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
         (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.cons);
         (on_goal 8 => apply EvLe.var); (on_goal 9 => apply EvLe.lit);
         (on_goal 13 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => rfl);
         (on_goal 5 => omega); (on_goal 5 => rfl); (on_goal 5 => assumption);
         (on_goal 4 => apply Runs.evle ?hargs68610_34 ?hrun68610_34);
         (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.add);
         (on_goal 7 => apply EvLe.var); (on_goal 8 => apply EvLe.lit);
         (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.snd);
         (on_goal 14 => apply EvLe.var); (on_goal 16 => exact EvLL.nil); (on_goal 5 => rfl);
         (on_goal 5 => rfl); (on_goal 5 => rfl); (on_goal 5 => omega); (on_goal 5 => rfl);
         (on_goal 5 => omega); (on_goal 5 => rfl); (on_goal 5 => rfl);
         (on_goal 5 => assumption); rfl)
      · omega
    · simp only [addJunkL, hix, if_false, toVal_cons, toVal_cnode]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
         apply EvLe.iteF; apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl;
         rfl; rfl; simp [ * ]; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply Runs.evle ?hargs68724_17 ?hrun68724_17);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.add);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => apply EvLe.lit);
         (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.snd);
         (on_goal 13 => apply EvLe.var); (on_goal 15 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl);
         (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl);
         (on_goal 4 => assumption); rfl)
      · omega

theorem addJunk_runs (x : ℕ) (br : RT) (ns : List CNode) (hB : sz ns + 1000 < B) :
    Runs Δ' B fAddJunk [toVal x, toVal br, toVal ns] (toVal (addJunk x br ns)) (60 * sz ns + 20) := by
  have h1 := addJunkAux_runs hΔ B x br ns 0 (by omega)
  have hk : fAddJunkAux < B := by show 475 < B; omega
  refine Runs.mk (hΔ _ _ Δ_addJunk) ?_
  rw [addJunk_eq]
  apply EvLe.mono
  · (apply Runs.evle ?hargs69121_0 ?hrun69121_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

theorem branchRT_runs (v : ℕ) (chain : List (Finset ℕ)) (M : Finset ℕ) (hB : 1000 + 100 * (sz chain + sz M + 1) < B) :
    Runs Δ' B fBranchRT [toVal v, toVal chain, toVal M] (toVal (branchRT v chain M))
      (40 * sz chain + 40 * sz M + 100) := by
  have hE1 := Ext.trans extE1 hΔ
  induction chain with
  | nil =>
    have hi := Lib3.insert_runs (l3 hE1) B v M
    have hc := card_le_sz M
    refine Runs.mk (hΔ _ _ Δ_branchRT) ?_
    simp only [branchRT, List.foldr_nil, toVal_rt, toVal_nil]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply Runs.evle ?hargs69666_7 ?hrun69666_7; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption); apply EvLe.lit; omega; rfl)
    · have : sz ([] : List (Finset ℕ)) = 1 := rfl
      omega
  | cons X chain ih =>
    have ih := ih (by simp only [sz_cons] at hB; omega)
    have hk : fBranchRT < B := by show 477 < B; omega
    refine Runs.mk (hΔ _ _ Δ_branchRT) ?_
    simp only [branchRT, List.foldr_cons, toVal_rt, toVal_cons, toVal_nil] at ih ⊢
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply Runs.evle ?hargs70020_10 ?hrun70020_10);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
       (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl)
    · simp only [sz_cons]
      have := sz_pos X
      omega

end proofs

end E5C1

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5C2` -/

section

/-!
# E5 (layer C2): `processRun`, `applyKids`, `applyOpt`

Ids `480 …`:

| id | function | arguments |
|---|---|---|
| 480 `fMapP1` | `Option.map (· + 1)` | `[o]` |
| 481 `fEndStep` | the `endStep` of `processRun` | `[y, wp, w, ns]` |
| 482 `fPreStep` | the `preStep` of `processRun` | `[y, wp, pre, endS]` |
| 483 `fProcessRun` | `processRun` | `[v, pre, w, r]` |
| 484 `fApplyKids` | `applyKids` | `[v, ps, ks]` |
| 485 `fApplyOpt` | `applyOpt` | `[v, p, k]` |

The Lean `let`/`match` of `processRun` is exposed as `endStepL`, `preStepL` (`processRun_eq`).
Cost: `cPR s · wn w` where `wn` counts the nodes of the region plan.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

namespace Lax689794Proofs.Fun

namespace E5C2

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1

/-! ## the Lean side -/

def preStepL (y wp : List ℕ) (pre : Option CT.Cut) (endS : List CNode × Option ℕ) :
    List CNode × ℕ × Option ℕ :=
  match pre with
  | none => (endS.1, 0, endS.2)
  | some c => ((cutAt y wp c endS.1).1, (cutAt y wp c endS.1).2 + 1,
      if c.isT1 then endS.2.map (· + 1) else endS.2)

theorem processRun_eq (v : ℕ) (pre : Option CT.Cut) (w : CT.WPlan) (S : Finset ℕ) (ns : List CNode)
    (ks : List AR) :
    processRun v pre w (.run S ns ks) =
      .run S (addV v (preStepL (Lax689794Proofs.Seq.typical (ns.map (fun n => n.bag.card))) (witnesses (ns.map (fun n => n.bag.card)))
          pre (endStepL (Lax689794Proofs.Seq.typical (ns.map (fun n => n.bag.card))) (witnesses (ns.map (fun n => n.bag.card))) w ns)).2.1
        (preStepL (Lax689794Proofs.Seq.typical (ns.map (fun n => n.bag.card))) (witnesses (ns.map (fun n => n.bag.card)))
          pre (endStepL (Lax689794Proofs.Seq.typical (ns.map (fun n => n.bag.card))) (witnesses (ns.map (fun n => n.bag.card))) w ns)).2.2
        (preStepL (Lax689794Proofs.Seq.typical (ns.map (fun n => n.bag.card))) (witnesses (ns.map (fun n => n.bag.card)))
          pre (endStepL (Lax689794Proofs.Seq.typical (ns.map (fun n => n.bag.card))) (witnesses (ns.map (fun n => n.bag.card))) w ns)).1)
        (match w with | .endAt _ => ks | .whole ps => applyKids v ps ks) := by
  cases w <;> cases pre <;> (simp only [processRun, endStepL, preStepL]; try rfl)

/-! ## the terms -/

abbrev size : ℕ := 486

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 486 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h480 : 480 ≤ f := by omega
    simp only [h480, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext1 : E5C1.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E5C1.Δ_lt h; simp [E5C1.size] at this; omega)

theorem extA : E5A.Δ ⊑ Δ := Ext.trans E5C1.extA ext1

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.trans E5C1.extE1 ext1

theorem Δ_mapP1 : Δ fMapP1 = some mapP1Tm := by
  simp [Δ, layerΔ_ge tbl (show 480 ≤ fMapP1 by decide)]; rfl

theorem Δ_endStep : Δ fEndStep = some endStepTm := by
  simp [Δ, layerΔ_ge tbl (show 480 ≤ fEndStep by decide)]; rfl

theorem Δ_preStep : Δ fPreStep = some preStepTm := by
  simp [Δ, layerΔ_ge tbl (show 480 ≤ fPreStep by decide)]; rfl

theorem Δ_processRun : Δ fProcessRun = some processRunTm := by
  simp [Δ, layerΔ_ge tbl (show 480 ≤ fProcessRun by decide)]; rfl

theorem Δ_applyKids : Δ fApplyKids = some applyKidsTm := by
  simp [Δ, layerΔ_ge tbl (show 480 ≤ fApplyKids by decide)]; rfl

theorem Δ_applyOpt : Δ fApplyOpt = some applyOptTm := by
  simp [Δ, layerΔ_ge tbl (show 480 ≤ fApplyOpt by decide)]; rfl

/-! ## witnesses are small -/

theorem wpush_snd_le (L : ℕ) : ∀ (st : List (ℕ × ℕ)) (y j : ℕ), (∀ p ∈ st, p.2 ≤ L) → j ≤ L →
    ∀ p ∈ wpush st y j, p.2 ≤ L
  | [], y, j, _, hj => by
    intro p hp; simp only [wpush, List.mem_singleton] at hp; subst hp; exact hj
  | (x, i) :: t, y, j, hst, hj => by
    intro p hp
    have hi : i ≤ L := hst (x, i) (by simp)
    have ht : ∀ q ∈ t, q.2 ≤ L := fun q hq => hst q (List.mem_cons_of_mem _ hq)
    rw [E1B.wpush_cons] at hp
    split_ifs at hp with h1 h2
    · simp only [List.mem_singleton] at hp; subst hp; exact hi
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hi
      · exact hj
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hi
      · exact wpush_snd_le L t y j ht hj p hp

theorem witnessesAux_snd_le (L : ℕ) : ∀ (l : List ℕ) (j : ℕ) (st : List (ℕ × ℕ)),
    (∀ p ∈ st, p.2 ≤ L) → j + l.length ≤ L → ∀ p ∈ witnessesAux j st l, p.2 ≤ L
  | [], j, st, hst, _ => by simpa [witnessesAux] using hst
  | y :: l, j, st, hst, hj => by
    simp only [witnessesAux]
    simp only [List.length_cons] at hj
    exact witnessesAux_snd_le L l (j + 1) (wpush st y j) (wpush_snd_le L st y j hst (by omega)) (by omega)

theorem witnesses_le (a : List ℕ) : ∀ e ∈ witnesses a, e ≤ a.length := by
  intro e he
  unfold witnesses at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  exact witnessesAux_snd_le a.length a 0 [] (by simp) (by omega) p hp

theorem cutAt_snd_le (y w : List ℕ) (L : ℕ) (hw : ∀ e ∈ w, e ≤ L) (c : CT.Cut) (ns : List CNode) :
    (cutAt y w c ns).2 ≤ L := by
  have key : ∀ f, w.getD f 0 ≤ L := by
    intro f
    by_cases hf : f < w.length
    · rw [List.getD_eq_getElem _ _ hf]; exact hw _ (List.getElem_mem hf)
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  cases c with
  | t1 f => simp only [cutAt]; exact key f
  | t2 f =>
    simp only [cutAt]
    split_ifs
    · exact key f
    · have := key (f + 1); omega

/-! ## sizes of the steps -/

theorem sz_endStep_le (y wp : List ℕ) (w : CT.WPlan) (ns : List CNode) :
    sz (endStepL y wp w ns).1 ≤ 2 * sz ns + 3 := by
  cases w with
  | endAt c => simp only [endStepL]; exact sz_cutAt_le y wp c ns
  | whole ps => simp only [endStepL]; omega

theorem endStep_snd_le (y wp : List ℕ) (L : ℕ) (hw : ∀ e ∈ wp, e ≤ L) (w : CT.WPlan) (ns : List CNode) :
    ∀ e, (endStepL y wp w ns).2 = some e → e ≤ L := by
  intro e he
  cases w with
  | endAt c =>
    simp only [endStepL, Option.some.injEq] at he
    rw [← he]; exact cutAt_snd_le y wp L hw c ns
  | whole ps => simp [endStepL] at he

theorem sz_preStep_le (y wp : List ℕ) (pre : Option CT.Cut) (endS : List CNode × Option ℕ) :
    sz (preStepL y wp pre endS).1 ≤ 2 * sz endS.1 + 3 := by
  cases pre with
  | none => simp only [preStepL]; omega
  | some c => simp only [preStepL]; exact sz_cutAt_le y wp c endS.1

theorem preStep_snd_le (y wp : List ℕ) (L : ℕ) (hw : ∀ e ∈ wp, e ≤ L) (pre : Option CT.Cut)
    (endS : List CNode × Option ℕ) (hE2 : ∀ e, endS.2 = some e → e ≤ L) :
    (preStepL y wp pre endS).2.1 ≤ L + 1 ∧ ∀ e, (preStepL y wp pre endS).2.2 = some e → e ≤ L + 1 := by
  cases pre with
  | none => simp only [preStepL]; exact ⟨by omega, fun e he => by have := hE2 e he; omega⟩
  | some c =>
    have h1 := cutAt_snd_le y wp L hw c endS.1
    refine ⟨by simp only [preStepL]; omega, fun e he => ?_⟩
    simp only [preStepL] at he
    split_ifs at he with hc
    · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
      have := hE2 e' he'; omega
    · have := hE2 e he; omega

/-! ## region plans: size measure -/

/-! ## sizes of the results -/

mutual
theorem wn_le_sz_rec : ∀ w : CT.WPlan, wn w ≤ sz w
  | .endAt c => by simp [wn, sz_pos]; have := sz_pos (CT.WPlan.endAt c); omega
  | .whole ps => by
    have := wnL_le_sz_rec ps
    have h : sz (CT.WPlan.whole ps) = sz ps + 2 := by simp only [sz, toVal_wp_whole, Val.size]; omega
    simp only [wn]; omega
theorem wnL_le_sz_rec : ∀ ps : List (Option CT.WPlan), wnL ps ≤ sz ps
  | [] => by simp [wnL]
  | p :: ps => by
    have := wnO_le_sz_rec p
    have := wnL_le_sz_rec ps
    simp only [wnL, sz_cons]; omega
theorem wnO_le_sz_rec : ∀ p : Option CT.WPlan, wnO p ≤ sz p
  | none => by simp [wnO]
  | some p => by
    have := wn_le_sz_rec p
    simp only [wnO, sz_some]; omega
end

theorem wn_le_sz_pair : (type_of% @wn_le_sz_rec) ∧ (type_of% @wnL_le_sz_rec) ∧ (type_of% @wnO_le_sz_rec) :=
  ⟨@wn_le_sz_rec, @wnL_le_sz_rec, @wnO_le_sz_rec⟩

theorem wn_le_sz : type_of% @wn_le_sz_rec := wn_le_sz_pair.1

/-! ## the lemmas -/

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem mapP1_runs (o : Option ℕ) (hB : 1 < B) (ho : ∀ e, o = some e → e + 2 < B) :
    Runs Δ' B fMapP1 [toVal o] (toVal (o.map (· + 1))) 12 := by
  refine Runs.mk (hΔ _ _ Δ_mapP1) ?_
  cases o with
  | none =>
    simp only [Option.map_none]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · omega
  | some e =>
    have := ho e rfl
    simp only [Option.map_some, toVal_some]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.lit; (on_goal 3 => apply EvLe.add); (on_goal 3 => apply EvLe.snd);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.lit); omega; rfl; rfl; omega;
       rfl; omega; rfl)
    · omega

theorem endStep_runs (y wp : List ℕ) (w : CT.WPlan) (ns : List CNode) (s : ℕ) (hy : y.length ≤ s)
    (hwp : wp.length ≤ s) (hns : sz ns ≤ s) (hB : 3000 + 400 * (s + 1) < B) :
    Runs Δ' B fEndStep [toVal y, toVal wp, toVal w, toVal ns] (toVal (endStepL y wp w ns)) (100 * s + 440) := by
  have hkc : fCutAt < B := lt_of_bnd hB (by decide)
  cases w with
  | endAt c =>
    have h1 := cutAt_runs (Ext.trans ext1 hΔ) B y wp c ns s hy hwp hns (by omega)
    refine Runs.mk (hΔ _ _ Δ_endStep) ?_
    simp only [endStepL, toVal_wp_endAt, toVal_pair, toVal_some]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; simp; apply EvLe.letE;
       apply Runs.evle ?hargs84896_11 ?hrun84896_11; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); rfl; omega; rfl; rfl)
    · omega
  | whole ps =>
    refine Runs.mk (hΔ _ _ Δ_endStep) ?_
    simp only [endStepL, toVal_wp_whole, toVal_pair, toVal_none]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply EvLe.cons; apply EvLe.var;
       (on_goal 2 => apply EvLe.lit); rfl; omega; rfl)
    · omega

theorem preStep_runs (y wp : List ℕ) (pre : Option CT.Cut) (endS : List CNode × Option ℕ) (s : ℕ)
    (hy : y.length ≤ s) (hwp : wp.length ≤ s) (hL : ∀ e ∈ wp, e ≤ s) (hE : sz endS.1 ≤ s)
    (hE2 : ∀ e, endS.2 = some e → e ≤ s) (hB : 3000 + 400 * (s + 1) < B) :
    Runs Δ' B fPreStep [toVal y, toVal wp, toVal pre, toVal endS] (toVal (preStepL y wp pre endS))
      (100 * s + 500) := by
  have hkc : fCutAt < B := lt_of_bnd hB (by decide)
  have hkm : fMapP1 < B := lt_of_bnd hB (by decide)
  have hB1 : 1 < B := by omega
  cases pre with
  | none =>
    refine Runs.mk (hΔ _ _ Δ_preStep) ?_
    simp only [preStepL, toVal_pair, toVal_none]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); rfl; omega; rfl; rfl)
    · omega
  | some c =>
    have h1 := cutAt_runs (Ext.trans ext1 hΔ) B y wp c endS.1 s hy hwp hE (by omega)
    have h2 := cutAt_snd_le y wp s hL c endS.1
    have h3 := mapP1_runs hΔ B endS.2 hB1 (fun e he => by have := hE2 e he; omega)
    refine Runs.mk (hΔ _ _ Δ_preStep) ?_
    cases c with
    | t1 f =>
      simp only [preStepL, toVal_pair, toVal_some, toVal_cut_t1, CT.Cut.isT1, if_true]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle ?hargs86209_7 ?hrun86209_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst);
         (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.add);
         (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLe.lit); (on_goal 11 => apply EvLe.iteT);
         (on_goal 11 => apply EvLe.eq); (on_goal 11 => apply EvLe.fst);
         (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.var);
         (on_goal 14 => apply EvLe.lit); (on_goal 11 => rfl); (on_goal 11 => omega);
         (on_goal 11 => rfl); (on_goal 11 => rfl); (on_goal 11 => simp);
         (on_goal 11 => apply Runs.evle ?hargs86209_43 ?hrun86209_43);
         (on_goal 14 => apply EvLL.cons); (on_goal 12 => apply EvLe.snd);
         (on_goal 12 => apply EvLe.var); (on_goal 14 => exact EvLL.nil); (on_goal 12 => rfl);
         (on_goal 12 => assumption); rfl; rfl; omega; rfl; omega; rfl)
        all_goals (first | omega | (simp; done) | (simp; omega))
      · omega
    | t2 f =>
      simp only [preStepL, toVal_pair, toVal_some, toVal_cut_t2, CT.Cut.isT1, Bool.false_eq_true, if_false]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle ?hargs86442_7 ?hrun86442_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst);
         (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.add);
         (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLe.lit); (on_goal 11 => apply EvLe.iteF);
         (on_goal 11 => apply EvLe.eq); (on_goal 11 => apply EvLe.fst);
         (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.var);
         (on_goal 14 => apply EvLe.lit); (on_goal 11 => rfl); (on_goal 11 => omega);
         (on_goal 11 => rfl); (on_goal 11 => rfl); (on_goal 11 => rfl);
         (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.var); rfl; rfl; omega; rfl;
         omega; rfl; rfl)
        all_goals (first | omega | (simp; done) | (simp; omega))
      · omega

omit hΔ in
theorem length_witnesses_le (a : List ℕ) : (witnesses a).length ≤ a.length := by
  have := E1B.length_witAux_le a [] 0
  simpa [witnesses] using this

mutual
theorem processRun_runs_rec (s : ℕ) (hB : 3000 + 400 * (8 * s + 16) < B) (v : ℕ) :
    ∀ (pre : Option CT.Cut) (w : CT.WPlan) (r : AR), sz r ≤ s →
    Runs Δ' B fProcessRun [toVal v, toVal pre, toVal w, toVal r] (toVal (processRun v pre w r))
      (cPR s * wn w)
  | pre, .endAt c, .run S ns ks, hr => by
    have hns : sz ns ≤ s := by have := sz_c_lt S ns ks; omega
    have hE1 := Ext.trans extE1 hΔ
    have hΔA : E5A.Δ ⊑ Δ' := Ext.trans extA hΔ
    have hlen := length_le_sz ns
    have hc4 := sz_chain_ge ns
    have hB1 : 1 < B := by omega
    have hB2 : 3000 + 400 * (s + 1) < B := by omega
    have hB3 : 3000 + 400 * ((2 * s + 3) + 1) < B := by omega
    rw [processRun_eq]
    simp only [wn]
    generalize hsizes : ns.map (fun n => n.bag.card) = sizes
    have hsl : sizes.length = ns.length := by rw [← hsizes]; simp
    have hy : (Lax689794Proofs.Seq.typical sizes).length ≤ s := le_trans (E5.typical_length_le sizes) (by omega)
    have hwpl : (witnesses sizes).length ≤ s := le_trans (length_witnesses_le sizes) (by omega)
    have hL : ∀ e ∈ witnesses sizes, e ≤ s := fun e he => le_trans (witnesses_le sizes e he) (by omega)
    have hcards := cards_runs hΔA B ns (by omega)
    rw [hsizes] at hcards
    have htyp := E1A.typical_runs (eA hE1) B hB1 sizes
    have hwit := E1B.witnesses_runs (eB hE1) B sizes (by omega)
    have hend := endStep_runs hΔ B (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) (.endAt c) ns s hy hwpl hns hB2
    have hE := sz_endStep_le (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) (.endAt c) ns
    have hE2 := endStep_snd_le (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) s hL (.endAt c) ns
    generalize hend' : endStepL (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) (.endAt c) ns = endS at hend hE hE2 ⊢
    have hpre' := preStep_runs hΔ B (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) pre endS (2 * s + 3) (by omega) (by omega)
      (fun e he => by have := hL e he; omega) (by omega) (fun e he => by have := hE2 e he; omega) hB3
    have hS1 := sz_preStep_le (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) pre endS
    have hS2 := preStep_snd_le (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) s hL pre endS hE2
    generalize hpre'' : preStepL (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) pre endS = preS at hpre' hS1 hS2 ⊢
    have hadd := addV_runs (Ext.trans ext1 hΔ) B v preS.2.1 preS.2.2 preS.1 (by omega)
    have hk1 : fCards < B := lt_of_bnd hB2 (by decide)
    have hk2 : fEndStep < B := lt_of_bnd hB2 (by decide)
    have hk3 : fPreStep < B := lt_of_bnd hB2 (by decide)
    have hk4 : fAddV < B := lt_of_bnd hB2 (by decide)
    have hT : (sizes.length + 1) ^ 3 ≤ (s + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hT1 : s + 1 ≤ (s + 1) ^ 3 := le_pw (by omega) (by omega)
    have hcp : cPR s = 3000 * (s + 1) ^ 3 := rfl
    refine Runs.mk (hΔ _ _ Δ_processRun) ?_
    simp only [toVal_ar, toVal_wp_endAt]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs89704_1 ?hrun89704_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd);
       (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?hargs89704_10 ?hrun89704_10;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.letE; apply Runs.evle ?hargs89704_17 ?hrun89704_17;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.letE; apply Runs.evle ?hargs89704_24 ?hrun89704_24;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst);
       (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
       (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
       apply Runs.evle ?hargs89704_42 ?hrun89704_42; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.letE; apply Runs.evle ?hargs89704_58 ?hrun89704_58;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
       (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
       (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.fst);
       (on_goal 10 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.iteT);
       (on_goal 4 => apply EvLe.eq); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLe.lit); (on_goal 4 => rfl);
       (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => simp);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); rfl; rfl; rfl)
    · omega
  | pre, .whole ps, .run S ns ks, hr => by
    have hns : sz ns ≤ s := by have := sz_c_lt S ns ks; omega
    have hks : sz ks ≤ s := by have := sz_ks_lt S ns ks; omega
    have hE1 := Ext.trans extE1 hΔ
    have hΔA : E5A.Δ ⊑ Δ' := Ext.trans extA hΔ
    have hlen := length_le_sz ns
    have hlk := length_le_sz ks
    have hc4 := sz_chain_ge ns
    have hB1 : 1 < B := by omega
    have hB2 : 3000 + 400 * (s + 1) < B := by omega
    have hB3 : 3000 + 400 * ((2 * s + 3) + 1) < B := by omega
    have hK := applyKids_runs_rec s hB v ps ks hks
    rw [processRun_eq]
    simp only [wn]
    generalize hsizes : ns.map (fun n => n.bag.card) = sizes
    have hsl : sizes.length = ns.length := by rw [← hsizes]; simp
    have hy : (Lax689794Proofs.Seq.typical sizes).length ≤ s := le_trans (E5.typical_length_le sizes) (by omega)
    have hwpl : (witnesses sizes).length ≤ s := le_trans (length_witnesses_le sizes) (by omega)
    have hL : ∀ e ∈ witnesses sizes, e ≤ s := fun e he => le_trans (witnesses_le sizes e he) (by omega)
    have hcards := cards_runs hΔA B ns (by omega)
    rw [hsizes] at hcards
    have htyp := E1A.typical_runs (eA hE1) B hB1 sizes
    have hwit := E1B.witnesses_runs (eB hE1) B sizes (by omega)
    have hend := endStep_runs hΔ B (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) (.whole ps) ns s hy hwpl hns hB2
    simp only [toVal_wp_whole] at hend
    have hE := sz_endStep_le (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) (.whole ps) ns
    have hE2 := endStep_snd_le (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) s hL (.whole ps) ns
    generalize hend' : endStepL (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) (.whole ps) ns = endS at hend hE hE2 ⊢
    have hpre' := preStep_runs hΔ B (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) pre endS (2 * s + 3) (by omega) (by omega)
      (fun e he => by have := hL e he; omega) (by omega) (fun e he => by have := hE2 e he; omega) hB3
    have hS1 := sz_preStep_le (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) pre endS
    have hS2 := preStep_snd_le (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) s hL pre endS hE2
    generalize hpre'' : preStepL (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) pre endS = preS at hpre' hS1 hS2 ⊢
    have hadd := addV_runs (Ext.trans ext1 hΔ) B v preS.2.1 preS.2.2 preS.1 (by omega)
    have hk1 : fCards < B := lt_of_bnd hB2 (by decide)
    have hk2 : fEndStep < B := lt_of_bnd hB2 (by decide)
    have hk3 : fPreStep < B := lt_of_bnd hB2 (by decide)
    have hk4 : fAddV < B := lt_of_bnd hB2 (by decide)
    have hk5 : fApplyKids < B := lt_of_bnd hB2 (by decide)
    have hT : (sizes.length + 1) ^ 3 ≤ (s + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hT1 : s + 1 ≤ (s + 1) ^ 3 := le_pw (by omega) (by omega)
    have hcp : cPR s = 3000 * (s + 1) ^ 3 := rfl
    have e : cPR s * (1 + wnL ps) = cPR s + cPR s * wnL ps := by ring
    refine Runs.mk (hΔ _ _ Δ_processRun) ?_
    simp only [toVal_ar, toVal_wp_whole]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs92770_1 ?hrun92770_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd);
       (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?hargs92770_10 ?hrun92770_10;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.letE; apply Runs.evle ?hargs92770_17 ?hrun92770_17;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.letE; apply Runs.evle ?hargs92770_24 ?hrun92770_24;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst);
       (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
       (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
       apply Runs.evle ?hargs92770_42 ?hrun92770_42; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.letE; apply Runs.evle ?hargs92770_58 ?hrun92770_58;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
       (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
       (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.fst);
       (on_goal 10 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.iteF);
       (on_goal 4 => apply EvLe.eq); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLe.lit); (on_goal 4 => rfl);
       (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => apply Runs.evle ?hargs92770_93 ?hrun92770_93);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => apply EvLL.cons);
       (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.var); (on_goal 11 => exact EvLL.nil); (on_goal 5 => rfl);
       (on_goal 5 => rfl); (on_goal 5 => rfl); (on_goal 5 => assumption); rfl; rfl)
    · rw [e]; omega

theorem applyKids_runs_rec (s : ℕ) (hB : 3000 + 400 * (8 * s + 16) < B) (v : ℕ) :
    ∀ (ps : List (Option CT.WPlan)) (ks : List AR), sz ks ≤ s →
    Runs Δ' B fApplyKids [toVal v, toVal ps, toVal ks] (toVal (applyKids v ps ks))
      (cPR s * wnL ps + 60 * ks.length + 8)
  | [], ks, hks => by
    refine Runs.mk (hΔ _ _ Δ_applyKids) ?_
    simp only [applyKids, wnL]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · omega
  | p :: ps, [], hks => by
    refine Runs.mk (hΔ _ _ Δ_applyKids) ?_
    simp only [applyKids]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · omega
  | p :: ps, k :: ks, hks => by
    have hk : sz k ≤ s := by have := sz_head_lt k ks; omega
    have hks' : sz ks ≤ s := by have := sz_tail_lt k ks; omega
    have h1 := applyOpt_runs_rec s hB v p k hk
    have h2 := applyKids_runs_rec s hB v ps ks hks'
    have hB2 : 3000 + 400 * (s + 1) < B := by omega
    have hk1 : fApplyOpt < B := lt_of_bnd hB2 (by decide)
    have hk2 : fApplyKids < B := lt_of_bnd hB2 (by decide)
    refine Runs.mk (hΔ _ _ Δ_applyKids) ?_
    simp only [applyKids, wnL, toVal_cons, List.length_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle ?hargs93912_13 ?hrun93912_13; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption);
       apply Runs.evle ?hargs93912_27 ?hrun93912_27; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · have e : cPR s * (wnO p + wnL ps) = cPR s * wnO p + cPR s * wnL ps := by ring
      rw [e]; omega

theorem applyOpt_runs_rec (s : ℕ) (hB : 3000 + 400 * (8 * s + 16) < B) (v : ℕ) :
    ∀ (p : Option CT.WPlan) (k : AR), sz k ≤ s →
    Runs Δ' B fApplyOpt [toVal v, toVal p, toVal k] (toVal (applyOpt v p k)) (cPR s * wnO p + 20)
  | none, k, hk => by
    refine Runs.mk (hΔ _ _ Δ_applyOpt) ?_
    simp only [applyOpt, wnO]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · omega
  | some p, k, hk => by
    have h1 := processRun_runs_rec s hB v none p k hk
    have hB2 : 3000 + 400 * (s + 1) < B := by omega
    have hk1 : fProcessRun < B := lt_of_bnd hB2 (by decide)
    refine Runs.mk (hΔ _ _ Δ_applyOpt) ?_
    simp only [applyOpt, wnO, toVal_some]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs94696_6 ?hrun94696_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => omega);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · omega

end

end proofs

theorem processRun_runs_pair : (type_of% @processRun_runs_rec) ∧ (type_of% @applyKids_runs_rec) ∧ (type_of% @applyOpt_runs_rec) :=
  ⟨@processRun_runs_rec, @applyKids_runs_rec, @applyOpt_runs_rec⟩

theorem processRun_runs : type_of% @processRun_runs_rec := processRun_runs_pair.1

end E5C2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5C3` -/

section

/-!
# E5 (layer C3): `applyAt`, `applyRun`, `applyPlan`

Ids `490 …`:

| id | function | arguments |
|---|---|---|
| 490 `fAttCut` | the cut of `applyAt` for an attach plan | `[y, wp, c, ns]` |
| 491 `fApplyAt` | `applyAt` | `[v, p, r]` |
| 492 `fModifyRun` | `modifyNth (applyRun v p rest) i` | `[v, p, rest, i, ks]` |
| 493 `fApplyRun` | `applyRun` | `[v, p, path, r]` |
| 494 `fApplyPlan` | `applyPlan` | `[v, N, Bd, path, p, t]` |

`applyPlan v N Bd path p t = (applyRun v p path (analyze Bd t)).toRT`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

namespace Lax689794Proofs.Fun

namespace E5C3

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1 E5C2

/-! ## the Lean side -/

/-- the cut of `applyAt` for an attach plan -/
def attCut (y wp : List ℕ) (c : Option CT.Cut) (ns : List CNode) : List CNode × ℕ :=
  match c with
  | none => (ns, ns.length - 1)
  | some ct => cutAt y wp ct ns

theorem applyAt_att (v : ℕ) (c : Option CT.Cut) (chain : List (Finset ℕ)) (M S : Finset ℕ) (ns : List CNode)
    (ks : List AR) :
    applyAt v (.att c chain M) (.run S ns ks) =
      .run S (addJunk (attCut (Lax689794Proofs.Seq.typical (ns.map (fun n => n.bag.card)))
          (witnesses (ns.map (fun n => n.bag.card))) c ns).2 (branchRT v chain M)
        (attCut (Lax689794Proofs.Seq.typical (ns.map (fun n => n.bag.card)))
          (witnesses (ns.map (fun n => n.bag.card))) c ns).1) ks := by
  cases c <;> simp only [applyAt, attCut]

/-! ## the terms -/

theorem ext2 : E5C2.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E5C2.Δ_lt h; simp [E5C2.size] at this; omega)

theorem ext1 : E5C1.Δ ⊑ Δ := Ext.trans E5C2.ext1 ext2

theorem extA : E5A.Δ ⊑ Δ := Ext.trans E5C2.extA ext2

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.trans E5C2.extE1 ext2

theorem Δ_attCut : Δ fAttCut = some attCutTm := by
  simp [Δ, layerΔ_ge tbl (show 490 ≤ fAttCut by decide)]; rfl

theorem Δ_applyAt : Δ fApplyAt = some applyAtTm := by
  simp [Δ, layerΔ_ge tbl (show 490 ≤ fApplyAt by decide)]; rfl

theorem Δ_modifyRun : Δ fModifyRun = some modifyRunTm := by
  simp [Δ, layerΔ_ge tbl (show 490 ≤ fModifyRun by decide)]; rfl

theorem Δ_applyRun : Δ fApplyRun = some applyRunTm := by
  simp [Δ, layerΔ_ge tbl (show 490 ≤ fApplyRun by decide)]; rfl

/-! ## sizes -/

theorem sz_attCut_le (y wp : List ℕ) (c : Option CT.Cut) (ns : List CNode) :
    sz (attCut y wp c ns).1 ≤ 2 * sz ns + 3 := by
  cases c with
  | none => simp only [attCut]; omega
  | some ct => simp only [attCut]; exact sz_cutAt_le y wp ct ns

/-! ## the lemmas -/

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem attCut_runs (y wp : List ℕ) (c : Option CT.Cut) (ns : List CNode) (s : ℕ) (hy : y.length ≤ s)
    (hwp : wp.length ≤ s) (hns : sz ns ≤ s) (hB : 3000 + 400 * (s + 1) < B) :
    Runs Δ' B fAttCut [toVal y, toVal wp, toVal c, toVal ns] (toVal (attCut y wp c ns)) (100 * s + 460) := by
  have hE1 := Ext.trans extE1 hΔ
  have hlen := length_le_sz ns
  have hkc : fCutAt < B := lt_of_bnd hB (by decide)
  cases c with
  | none =>
    have h1 := Lib1.length_runs (l1 hE1) B ns (by omega)
    refine Runs.mk (hΔ _ _ Δ_attCut) ?_
    simp only [attCut, toVal_pair, toVal_none]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.sub);
       (on_goal 2 => apply Runs.evle ?hargs102961_9 ?hrun102961_9);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl)
    · omega
  | some ct =>
    have h1 := cutAt_runs (Ext.trans ext1 hΔ) B y wp ct ns s hy hwp hns (by omega)
    refine Runs.mk (hΔ _ _ Δ_attCut) ?_
    simp only [attCut, toVal_some]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs103177_6 ?hrun103177_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · omega

theorem applyAt_runs (s : ℕ) (hB : 3000 + 400 * (8 * s + 16) < B) (v : ℕ) (p : CT.Plan) (r : AR)
    (hr : sz r ≤ s) (hp : sz p ≤ s) :
    Runs Δ' B fApplyAt [toVal v, toVal p, toVal r] (toVal (applyAt v p r)) (cAA s p + 20) := by
  have hE1 := Ext.trans extE1 hΔ
  have hΔA : E5A.Δ ⊑ Δ' := Ext.trans extA hΔ
  have hB2 : 3000 + 400 * (s + 1) < B := by omega
  have hB1 : 1 < B := by omega
  cases p with
  | top pre w =>
    have h4 : sz (CT.Plan.top pre w) = sz pre + sz w + 3 := sz_plan_top pre w
    have hw := wn_le_sz w
    have h1 := processRun_runs (Ext.trans ext2 hΔ) B s hB v pre w r hr
    have hk : fProcessRun < B := lt_of_bnd hB2 (by decide)
    refine Runs.mk (hΔ _ _ Δ_applyAt) ?_
    simp only [applyAt, toVal_plan_top]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply Runs.evle ?hargs103974_10 ?hrun103974_10;
       (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
       (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
       (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · unfold cAA; simp only [wnP]; omega
  | att c chain M =>
    obtain ⟨S, ns, ks⟩ := r
    have hns : sz ns ≤ s := by have := sz_c_lt S ns ks; omega
    have hlen := length_le_sz ns
    have hc4 := sz_chain_ge ns
    have h4 : sz (CT.Plan.att c chain M) = sz c + sz chain + sz M + 4 := sz_plan_att c chain M
    rw [applyAt_att]
    generalize hsizes : ns.map (fun n => n.bag.card) = sizes
    have hsl : sizes.length = ns.length := by rw [← hsizes]; simp
    have hy : (Lax689794Proofs.Seq.typical sizes).length ≤ s := le_trans (E5.typical_length_le sizes) (by omega)
    have hwpl : (witnesses sizes).length ≤ s := le_trans (length_witnesses_le sizes) (by omega)
    have hcards := cards_runs (Ext.trans extA hΔ) B ns (by omega)
    rw [hsizes] at hcards
    have htyp := E1A.typical_runs (eA hE1) B hB1 sizes
    have hwit := E1B.witnesses_runs (eB hE1) B sizes (by omega)
    have hatt := attCut_runs hΔ B (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) c ns s hy hwpl hns hB2
    have hSz := sz_attCut_le (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) c ns
    generalize hat' : attCut (Lax689794Proofs.Seq.typical sizes) (witnesses sizes) c ns = cr at hatt hSz ⊢
    have hbr := E5C1.branchRT_runs (Ext.trans ext1 hΔ) B v chain M (by omega)
    have hadd := E5C1.addJunk_runs (Ext.trans ext1 hΔ) B cr.2 (branchRT v chain M) cr.1 (by omega)
    have hk1 : fCards < B := lt_of_bnd hB2 (by decide)
    have hk2 : fAttCut < B := lt_of_bnd hB2 (by decide)
    have hk3 : fAddJunk < B := lt_of_bnd hB2 (by decide)
    have hk4 : fBranchRT < B := lt_of_bnd hB2 (by decide)
    have hT : (sizes.length + 1) ^ 3 ≤ (s + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hT1 : s + 1 ≤ (s + 1) ^ 3 := le_pw (by omega) (by omega)
    have hcp : cPR s = 3000 * (s + 1) ^ 3 := rfl
    refine Runs.mk (hΔ _ _ Δ_applyAt) ?_
    simp only [toVal_plan_att, toVal_ar]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; simp; apply EvLe.letE;
       apply Runs.evle ?hargs105898_11 ?hrun105898_11; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd);
       (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => assumption); apply EvLe.letE;
       apply Runs.evle ?hargs105898_20 ?hrun105898_20; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => assumption); apply EvLe.letE;
       apply Runs.evle ?hargs105898_27 ?hrun105898_27; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => assumption); apply EvLe.letE;
       apply Runs.evle ?hargs105898_34 ?hrun105898_34; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 8 => apply EvLL.cons);
       (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.var); (on_goal 11 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply Runs.evle ?hargs105898_57 ?hrun105898_57);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply Runs.evle ?hargs105898_62 ?hrun105898_62);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.fst);
       (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.snd);
       (on_goal 9 => apply EvLe.var); (on_goal 13 => apply EvLL.cons);
       (on_goal 13 => apply EvLe.snd); (on_goal 13 => apply EvLe.snd);
       (on_goal 13 => apply EvLe.snd); (on_goal 13 => apply EvLe.var);
       (on_goal 17 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => rfl);
       (on_goal 8 => rfl); (on_goal 8 => assumption); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
       (on_goal 3 => apply EvLe.var); rfl; rfl)
    · unfold cAA; simp only [wnP]; omega

theorem verified_applyRun_runs (s : ℕ) (hB : 3000 + 400 * (8 * s + 16) < B) (v : ℕ) (p : CT.Plan) (hp : sz p ≤ s) :
    ∀ (path : List ℕ) (r : AR), sz r ≤ s →
    Runs Δ' B fApplyRun [toVal v, toVal p, toVal path, toVal r] (toVal (applyRun v p path r))
      (path.length * (20 * s + 60) + cAA s p + 40)
  | [], r, hr => by
    have h1 := applyAt_runs hΔ B s hB v p r hr hp
    have hB2 : 3000 + 400 * (s + 1) < B := by omega
    have hk : fApplyAt < B := lt_of_bnd hB2 (by decide)
    refine Runs.mk (hΔ _ _ Δ_applyRun) ?_
    simp only [applyRun, toVal_nil, List.length_nil]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp;
       apply Runs.evle ?hargs106554_6 ?hrun106554_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · omega
  | i :: rest, .run S ns ks, hr => by
    have ih := verified_applyRun_runs s hB v p hp rest
    have hks : sz ks ≤ s := by have := sz_ks_lt S ns ks; omega
    have hB2 : 3000 + 400 * (s + 1) < B := by omega
    have hk1 : fModifyRun < B := lt_of_bnd hB2 (by decide)
    have hk2 : fApplyRun < B := lt_of_bnd hB2 (by decide)
    have hmod : ∀ (l : List AR) (i : ℕ), sz l ≤ s →
        Runs Δ' B fModifyRun [toVal v, toVal p, toVal rest, toVal i, toVal l]
          (toVal (modifyNth (applyRun v p rest) i l))
          (20 * l.length + 20 + (rest.length * (20 * s + 60) + cAA s p + 40)) := by
      intro l
      induction l with
      | nil =>
        intro i _
        refine Runs.mk (hΔ _ _ Δ_modifyRun) ?_
        simp only [modifyNth]
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
        · omega
      | cons k l ihl =>
        intro i hl
        have hk : sz k ≤ s := by have := sz_head_lt k l; omega
        have hl' : sz l ≤ s := by have := sz_tail_lt k l; omega
        refine Runs.mk (hΔ _ _ Δ_modifyRun) ?_
        cases i with
        | zero =>
          have h1 := ih k hk
          simp only [modifyNth, toVal_cons]
          apply EvLe.mono
          · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
             apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega;
             rfl; rfl; simp; apply EvLe.cons;
             apply Runs.evle ?hargs107737_16 ?hrun107737_16;
             (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
             (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
             (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
             (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
             (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil);
             (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
             (on_goal 2 => rfl); (on_goal 2 => assumption); apply EvLe.snd;
             apply EvLe.var; rfl)
          · simp only [List.length_cons]; omega
        | succ i =>
          have h1 := ihl i hl'
          simp only [modifyNth, toVal_cons]
          apply EvLe.mono
          · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
             apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega;
             rfl; rfl; rfl; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
             (on_goal 3 => apply Runs.evle ?hargs107920_18 ?hrun107920_18);
             (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
             (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
             (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
             (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.sub);
             (on_goal 7 => apply EvLe.var); (on_goal 8 => apply EvLe.lit);
             (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.snd);
             (on_goal 13 => apply EvLe.var); (on_goal 15 => exact EvLL.nil);
             (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl);
             (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl);
             (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
          · simp only [List.length_cons]; omega
    have h1 := hmod ks i hks
    have hl := length_le_sz ks
    have e : (rest.length + 1) * (20 * s + 60) = rest.length * (20 * s + 60) + (20 * s + 60) := by ring
    refine Runs.mk (hΔ _ _ Δ_applyRun) ?_
    simp only [applyRun, toVal_ar, toVal_cons, List.length_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd);
       (on_goal 3 => apply EvLe.var);
       (on_goal 6 => apply Runs.evle ?hargs108269_13 ?hrun108269_13);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.snd);
       (on_goal 9 => apply EvLe.var); (on_goal 11 => apply EvLL.cons);
       (on_goal 11 => apply EvLe.fst); (on_goal 11 => apply EvLe.var);
       (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.snd);
       (on_goal 13 => apply EvLe.snd); (on_goal 13 => apply EvLe.var);
       (on_goal 16 => exact EvLL.nil); (on_goal 7 => rfl); (on_goal 7 => rfl);
       (on_goal 7 => rfl); (on_goal 7 => rfl); (on_goal 7 => rfl); (on_goal 7 => assumption);
       rfl; rfl)
    · rw [e]; omega

end proofs

end E5C3

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5R` -/

/-!
# E5 (layer R): `realIntro`

Ids `500 …`:

| id | function | arguments |
|---|---|---|
| 500 `fEntLeY` | `decide (y.foldr max 0 ≤ kmax)` | `[kmax, y]` |
| 501 `fEntLeL` | `decide (CT.maxEntryL ks ≤ kmax)` | `[kmax, ks]` |
| 502 `fEntLe` | `decide (c.maxEntry ≤ kmax)` | `[kmax, c]` |
| 503 `fPredIntro` | the predicate of `realIntro`'s `find?` (context `(target, kmax)`) | `[ctx, r]` |
| 504 `fRealIntro` | `realIntro` (the id of `introPlans` is the first argument) | `[ip, kmax, v, N, Bd, t, target]` |
-/

/-! ## the terms -/

/-! ## `maxEntry ≤ kmax` -/

/-! ### `Lax689794Proofs.Fun.E5D` -/

/-!
# E5 (layer D): `mergeChain`, `mergeAR`, `mergeKids`, `mergeReal`, `realJoin`

Ids `520 …`:

| id | function | arguments |
|---|---|---|
| 520 `fMergeChain` | `mergeChain` | `[na, nb, prev, path]` |
| 521 `fMergeAR` | `mergeAR` | `[a, b, target]` |
| 522 `fMergeKids` | `mergeKids` | `[ka, kb, tk]` |
| 523 `fMergeReal` | `mergeReal` | `[Bd, ta, tb, target]` |
| 524 `fPredJoin` | the predicate `fun d => domCB d target` of `realJoin` (context `target`) | `[target, d]` |
| 525 `fRealJoin` | `realJoin` | `[kmax, Bd, ta, tb, target]` |
| 526 `fFlagI` / 527 `fFlagJ` | the "first visit" flags of `mergeChain` | `[prev, i]` / `[prev, j]` |

The lattice path search is E1's `findPath` (id `E1D.fFindPath = 156`).
-/

/-! ## the Lean side -/

/-! ## the terms -/

/-! ## sizes -/

/-! ## size of the merged analysis -/

/-! ## chain cardinalities and the cost constants -/

/-! ## the lemmas -/

/-! ### `Lax689794Proofs.Fun.E5W` -/

/-!
# E5 (layer W): tuple-argument wrappers and the `Embeds` statements

Ids `530 …` (the functions of `Embeds` take *one* argument, the tuple):

| id | wrapper of | argument tuple |
|---|---|---|
| 530 `fAnalyzeP` | `analyze` | `(Bd, t)` |
| 531 `fCutAtP` | `cutAt` | `(y, w, c, ns)` |
| 532 `fApplyPlanP` | `applyPlan` | `(v, N, Bd, path, p, t)` |
| 533 `fMergeRealP` | `mergeReal` | `(Bd, ta, tb, target)` |
| 534 `fRealIntroP` | `realIntro` | `(ip, kmax, v, N, Bd, t, target)` (`ip` = id of `introPlans`) |
| 535 `fRealJoinP` | `realJoin` | `(kmax, Bd, ta, tb, target)` |

Tuples are right-nested pairs, `(a, b, c) = (a, (b, c))`.  Every `embeds_*` theorem is stated for an arbitrary table
`Δ'` extending `E5W.Δ` (equivalently `e5Δ`, see `E5Tbl`) and the hypothesis records `Ext5` (norm, key, domC),
`ExtIP` (introPlans), `ExtJ` (joinC), which the assembler instantiates by the theorems of WPs E2/E3.
The costs are `κ · (S+1)^d`-shaped in the size `S` of the argument (and, for `realIntro`/`realJoin`, of the list of plans/join
options), plus the symbolic costs of the external functions; see the docstrings.
-/

/-! ## the terms -/

/-! ## costs -/

/-! ## the `Embeds` statements -/

/-! ### `Lax689794Proofs.Fun.E5Tbl` -/

/-!
# E5: the table `e5Tbl` (ids `448 … 535`) and its assembly

`e5Tbl : ℕ → Option Tm` is the union of the layer tables `E5A … E5W` (disjoint ids), `e5Δ = layerΔ e1Δ 448 e5Tbl`
(the E1 functions are contained in it: E5 calls `typical`, `witnesses`, `findPath`).  `E5W.Δ = e5Δ` (`e5_eq`).

**How the assembler uses it.**  Let `T` be the assembled table (`layerΔ Lib.Δ 128 T` the assembled Δ).  If `e1Tbl ⊑ T` and
`e5Tbl ⊑ T` then `e5Δ ⊑ layerΔ Lib.Δ 128 T` (`ext_asm`; `ext_orElse_left/right` for the two usual shapes of `T`), and every
theorem `embeds_* : … Δ' …` of `E5W`, stated for `Δ' ⊒ E5W.Δ`, applies to `Δ' := layerΔ Lib.Δ 128 T`.  External functions:
`CT.norm` (id `E5.idNorm = 166`), `decide (key S a ≤ key S b)` (`E5.idKeyLe = 162`), `CT.domCB` (`E5.idDomC = 181`),
`CT.joinC` (`E5.idJoinC = 177`) come from E2, `CT.introPlans` from E3 (its id is `ExtIP.ip`); they are hypotheses
(`Ext5`, `ExtJ`, `ExtIP` of `E5Ext`).
-/

/-! ### `Lax689794Proofs.Fun.E5Inst` -/

/-!
# E5: discharging the external hypotheses from the theorems of E2 and E3

`E5Ext` states what E5 needs from `norm`, `key`, `domCB`, `joinC` (E2) and `introPlans` (E3) as hypothesis records.  Here they
are *instantiated* by the proved theorems `E2.norm_runs_e12`, `E2.keyLe_runs`, `E2.domC_runs_e12`, `E2.joinC_runs_e12`,
`E3C.introPlans_runs` (with abstract costs equal to the thresholds of those theorems, so that the `Runs` facts are
`Runs.mono`-weakened).  Nothing of E5 depends on this file: it is the glue for the assembler.

* `ext5_e2 L` : `Ext5 Δ'` for every `Δ'` containing `e2Δ 152` and `e1Δ`; `Ext5.PD s a b := RB s L a ∧ RB s L b`
  (run sequences of length `≤ L`).
* `extJ_e2` : `ExtJ Δ'` (`PJ kmax a b := ∃ B0, a.Wf B0 kmax ∧ b.Wf B0 kmax`).
* `extIP_e3 …` : `ExtIP Δ'` (`ip = 325`) from `E3C.introPlans_runs`, for the parameters of that theorem.
-/

/-! ## a worked assembly: E1 + E2 + E3 + E5 -/

end SourceModule73


theorem solution : type_of% @Lax689794Proofs.Fun.E5C3.verified_applyRun_runs := @Lax689794Proofs.Fun.E5C3.verified_applyRun_runs

/-
Source attribution
The treewidth algorithm and its correctness proof are from yuvalyitz/treewidth-lax, commit b6743cf02087f552d8f023581f4718e68c42e444. The word-RAM semantics are from lax-archive/lax-submissions, commit 9394e531cc51cb67a0214bca3f9264dfe97ba5c7, word-ram/. The local streaming header and uniform output bounds extend these sources. Project-local proof tactics have been expanded into ordinary Lean proof steps.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
