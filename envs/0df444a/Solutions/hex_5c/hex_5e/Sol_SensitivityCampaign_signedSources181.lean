-- Prove2me | solution 1 for SensitivityCampaign.signedSources181
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-11-29T10:19:32.983302+00:00
-- url     : https://prove2.me/submissions/08826d77-1b52-4054-868c-115348dc986f

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Data.List.Pairwise
import Init.Data.Nat.Bitwise.Lemmas
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 0


-- Source module: Graph144Signed
namespace Lean214.Graph144

/-- A cyclic tournament whose arcs carry the quiet socket at their head. -/
structure Signed (G : ℕ) [NeZero G] where
  label : ZMod G → Option Bool
  label_zero : label 0 = none
  label_isSome_flip : ∀ {d : ZMod G}, d ≠ 0 → (label d).isSome = !(label (-d)).isSome
  label_degree : (Finset.univ.filter fun d => (label d).isSome).card = (G - 1) / 2

namespace Signed

variable {G : ℕ} [NeZero G] (g : Signed G)

def arrows (x : ZMod G) : Finset (ZMod G) :=
  Finset.univ.filter fun y => (g.label (y - x)).isSome

@[simp] theorem mem_arrows {x y : ZMod G} : y ∈ g.arrows x ↔ (g.label (y - x)).isSome = true := by
  simp [arrows]

theorem degree (x : ZMod G) : (g.arrows x).card = (G - 1) / 2 := by
  rw [← g.label_degree]
  exact Finset.card_equiv (Equiv.addRight (-x)) (by intro i; simp [sub_eq_add_neg])

theorem arrows_irrefl (x : ZMod G) : x ∉ g.arrows x := by simp [g.label_zero]

theorem arrows_asymm {x y : ZMod G} (h : y ∈ g.arrows x) : x ∉ g.arrows y := by
  have ne : y - x ≠ 0 := by
    intro he
    simp [he, g.label_zero] at h
  have f := g.label_isSome_flip ne
  rw [neg_sub, g.mem_arrows.mp h] at f
  cases hh : g.label (x - y) with
  | none => simp [hh]
  | some b => simp [hh] at f

theorem arrows_total {x y : ZMod G} (h : x ≠ y) : y ∈ g.arrows x ∨ x ∈ g.arrows y := by
  have f := g.label_isSome_flip (sub_ne_zero.mpr h.symm)
  rw [neg_sub] at f
  simp only [mem_arrows]
  cases hy : (g.label (x-y)).isSome <;> simp [hy] at f ⊢
  exact f

/-- The signed vertices of a cross-group quiet configuration. -/
def linked (x y : ZMod G × Bool) : Prop :=
  g.label (y.1 - x.1) = some y.2 ∨ g.label (x.1 - y.1) = some x.2

def coherent (S : Finset (ZMod G × Bool)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g.linked x y

def sourced (X : Finset (ZMod G)) (S : Finset (ZMod G × Bool)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ S, g.label (y.1 - x) = some y.2

theorem linked_groups_ne {x y : ZMod G × Bool} (h : g.linked x y) : x.1 ≠ y.1 := by
  intro he
  simp [linked, he, g.label_zero] at h

theorem linked_symm {x y : ZMod G × Bool} : g.linked x y ↔ g.linked y x := or_comm

end Signed

end Lean214.Graph144


-- Source module: Graph144FastLog
namespace Lean214.Graph144

/-- Find the highest bit by halving its position range at each step. -/
def logBound : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x =>
      let mid := 2^k
      let b := 2^mid
      if b ≤ x then mid + logBound k (x/b) else logBound k x

theorem logBound_eq (k x : Nat) (hx : x < 2^(2^k)) : logBound k x = x.log2 := by
  induction k generalizing x with
  | zero =>
    have hx' : x < 2 := hx
    have h : x = 0 ∨ x = 1 := by omega
    rcases h with rfl | rfl <;> rfl
  | succ k ih =>
    let mid : Nat := 2^k
    let b : Nat := 2^mid
    have bpos : 0 < b := by positivity
    have twice : 2^(2^(k+1)) = b*b := by
      change 2^(2^(k+1)) = 2^mid * 2^mid
      rw [← pow_add, pow_succ, Nat.mul_two]
    by_cases short : x < b
    · change (if b ≤ x then mid + logBound k (x/b) else logBound k x) = x.log2
      rw [if_neg (not_le.mpr short)]
      exact ih x short
    · have long : b ≤ x := Nat.le_of_not_gt short
      have divbound : x/b < b := (Nat.div_lt_iff_lt_mul bpos).mpr (twice ▸ hx)
      have hne : x/b ≠ 0 := by
        have h1 : 1 ≤ x/b := (Nat.le_div_iff_mul_le bpos).mpr (by simpa using long)
        omega
      have xne : x ≠ 0 := by omega
      obtain ⟨lo,hi⟩ := (Nat.log2_eq_iff hne).mp rfl
      change (if b≤x then mid + logBound k (x/b) else logBound k x) = x.log2
      rw [if_pos long, ih _ divbound, eq_comm, Nat.log2_eq_iff xne]
      constructor
      · rw [pow_add, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le bpos).mp lo
      · rw [Nat.add_assoc, pow_add, Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul bpos).mp hi

set_option exponentiation.threshold 4096 in
def fastLog (x : Nat) : Nat :=
  if x < 2^1024 then logBound 10 x else x.log2

theorem fastLog_eq (x : Nat) : fastLog x = x.log2 := by
  unfold fastLog
  split
  · exact logBound_eq 10 x ‹_›
  · rfl

end Lean214.Graph144


-- Source module: Graph144Clique
namespace Lean214.Graph144.CliqueCheck
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

/-- Candidate sets and adjacency rows are packed into natural-number bitsets. -/
def In (s v : Nat) : Prop := s.testBit v = true

def Sub (s t : Nat) : Prop := ∀ ⦃i⦄, In s i → In t i

def Clique (adj : Nat → Nat) (S : Finset Nat) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → In (adj x) y

private theorem in_and {s t v : Nat} : In (s &&& t) v ↔ In s v ∧ In t v := by
  simp only [In, Nat.testBit_and, Bool.and_eq_true]

private def clear (s v : Nat) : Nat := s ^^^ 2^v

private theorem in_clear {s v i : Nat} (h : In s v) :
    In (clear s v) i ↔ In s i ∧ i ≠ v := by
  unfold In clear at *
  simp only [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases eq : i = v
  · subst i; simp [h]
  · simp [eq, Ne.symm eq]

private def without (s t : Nat) : Nat := s ^^^ (s &&& t)

private theorem in_without {s t i : Nat} : In (without s t) i ↔ In s i ∧ ¬In t i := by
  simp only [In, without, Nat.testBit_xor, Nat.testBit_and]
  cases s.testBit i <;> cases t.testBit i <;> decide

private theorem in_log {s : Nat} (h : s ≠ 0) : In s (fastLog s) := by simpa only [In,fastLog_eq] using Nat.testBit_log2 h

/-- Greedily remove one independent class, maintaining eligibility under all
selected adjacency rows. Fuel bounds the number of selected vertices. -/
private def selectClass (adj : Nat → Nat) : Nat → Nat → Nat → List Nat × Nat
  | 0, _, rem => ([], rem)
  | fuel + 1, avail, rem =>
      if avail = 0 then ([], rem) else
        let v := fastLog avail
        let out := selectClass adj fuel (without (clear avail v) (adj v)) (clear rem v)
        (v :: out.1, out.2)

private theorem select_sound (adj : Nat → Nat) (fuel avail rem : Nat) (sub : Sub avail rem) :
    let out := selectClass adj fuel avail rem
    (∀ v ∈ out.1, In avail v) ∧
    (∀ v, In rem v ↔ v ∈ out.1 ∨ In out.2 v) ∧
    out.1.Pairwise (fun x y => ¬In (adj x) y) := by
  induction fuel generalizing avail rem with
  | zero => simp [selectClass]
  | succ fuel ih =>
    by_cases h : avail = 0
    · simp [selectClass, h]
    · simp only [selectClass, if_neg h]
      let v := fastLog avail
      have hv : In avail v := in_log h
      have hr : In rem v := sub hv
      have subs : Sub (without (clear avail v) (adj v)) (clear rem v) := by
        intro i hi
        obtain ⟨hx, hn⟩ := in_clear hv |>.mp (in_without.mp hi).1
        exact (in_clear hr).mpr ⟨sub hx, hn⟩
      obtain ⟨mem, cover, pair⟩ := ih _ _ subs
      refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨?_, pair⟩⟩
      · intro i hi
        rcases List.mem_cons.mp hi with (rfl | hi)
        · exact hv
        · exact ((in_clear hv).mp (in_without.mp (mem _ hi)).1).1
      · intro i
        have eq : In rem i ↔ i = v ∨ In (clear rem v) i := by
          rw [in_clear hr]
          by_cases hi : i = v
          · simpa [hi] using hr
          · simp [hi]
        rw [eq, cover, List.mem_cons, or_assoc]
      · intro i hi
        exact (in_without.mp (mem _ hi)).2

/-- Greedy coloring in descending order, as required by the branching test. -/
private def color (adj : Nat → Nat) (perClass : Nat) : Nat → Nat → Option (List (List Nat))
  | 0, rem => if rem = 0 then some [] else none
  | fuel + 1, rem =>
      if rem = 0 then some [] else
        let out := selectClass adj perClass rem rem
        (color adj perClass fuel out.2).map fun colors => colors ++ [out.1]

private def Coloring (adj : Nat → Nat) (colors : List (List Nat)) : Prop :=
  ∀ cls ∈ colors, cls.Pairwise (fun x y => ¬In (adj x) y)

private def Covered (colors : List (List Nat)) (x : Nat) : Prop :=
  ∃ cls ∈ colors, x ∈ cls

private theorem color_sound (adj : Nat → Nat) (perClass fuel rem : Nat) (cs : List (List Nat))
    (h : color adj perClass fuel rem = some cs) :
    Coloring adj cs ∧ ∀ x, In rem x → Covered cs x := by
  induction fuel generalizing rem cs with
  | zero =>
    by_cases hrem : rem = 0 <;> simp_all [color, Coloring, In]
  | succ fuel ih =>
    by_cases hrem : rem = 0
    · simp_all [color, Coloring, In]
    · let out := selectClass adj perClass rem rem
      have he : (color adj perClass fuel out.2).map (fun colors => colors ++ [out.1]) = some cs :=
        by simpa [color, hrem, out] using h
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp he
      have tailGood := ih out.2 xs hx
      have own := select_sound adj perClass rem rem (fun _ h => h)
      refine ⟨?_, ?_⟩
      · intro cls hc
        rcases List.mem_append.mp hc with (hc | hc)
        · exact tailGood.1 _ hc
        · simpa [List.mem_singleton.mp hc] using own.2.2
      · intro x hx
        rcases (own.2.1 _).mp hx with (hfirst | hr)
        · exact ⟨out.1, by simp, hfirst⟩
        · obtain ⟨cls, hc, hv⟩ := tailGood.2 x hr
          exact ⟨cls, List.mem_append_left _ hc, hv⟩

private theorem class_inter_card (adj : Nat → Nat) (cls : List Nat) (S : Finset Nat)
    (p : cls.Pairwise (fun x y => ¬In (adj x) y)) (cl : Clique adj S) :
    (S ∩ cls.toFinset).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxS, hxC⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyS, hyC⟩ := Finset.mem_inter.mp hy
  rw [List.mem_toFinset] at hxC hyC
  by_contra hn
  obtain ⟨i, hi, ex⟩ := List.getElem_of_mem hxC
  obtain ⟨j, hj, ey⟩ := List.getElem_of_mem hyC
  have hij : i ≠ j := by
    intro he
    subst j
    exact hn (ex.symm.trans ey)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hz := List.pairwise_iff_getElem.mp p i j hi hj hlt
    rw [ex, ey] at hz
    exact hz (cl x hxS y hyS hn)
  · have hz := List.pairwise_iff_getElem.mp p j i hj hi hgt
    rw [ex, ey] at hz
    exact hz (cl y hyS x hxS (Ne.symm hn))

private theorem coloring_card (adj : Nat → Nat) (cs : List (List Nat)) (S : Finset Nat)
    (C : Coloring adj cs) (cl : Clique adj S) (cover : ∀ x ∈ S, Covered cs x) :
    S.card ≤ cs.length := by
  induction cs generalizing S with
  | nil =>
    by_contra h
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by simpa only [List.length_nil, not_le] using h)
    obtain ⟨_,hno,_⟩ := cover v hv
    exact List.not_mem_nil hno
  | cons head rest ih =>
    let T := S \ head.toFinset
    have sub : T ⊆ S := Finset.sdiff_subset
    have trunc : T.card ≤ rest.length := by
      apply ih T (fun a h => C a (List.mem_cons_of_mem _ h))
      · exact fun v hv w hw ne => cl v (sub hv) w (sub hw) ne
      · intro v hv
        obtain ⟨hc,hn⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨cls, hcls, hvcls⟩ := cover v hc
        rcases List.mem_cons.mp hcls with (rfl | hh)
        · exact (hn (List.mem_toFinset.mpr hvcls)).elim
        · exact ⟨cls,hh,hvcls⟩
    have hin := class_inter_card adj head S (C _ (by simp)) cl
    have split : T.card + (S ∩ head.toFinset).card = S.card := by
      change (S \ head.toFinset).card + (S ∩ head.toFinset).card = S.card
      rw [Finset.card_sdiff_add_card_inter]
    simp only [List.length_cons]
    omega

/-- Check each branch for vertices in a single color class. -/
private def explore (child : Nat → Bool) (adj : Nat → Nat) : List Nat → Nat → Option Nat
  | [], rem => some rem
  | v :: more, rem =>
      if rem.testBit v then
        if child (rem &&& adj v) then explore child adj more (clear rem v) else none
      else explore child adj more rem

private theorem explore_sound (child : Nat → Bool) (adj : Nat → Nat) (k : Nat)
    (ih : ∀ b, child b = true → ∀ S, Clique adj S → (∀ x ∈ S, In b x) → S.card < k)
    (vs : List Nat) (rem res : Nat) (run : explore child adj vs rem = some res)
    (S : Finset Nat) (cl : Clique adj S) (bits : ∀ x ∈ S, In rem x) (size : k+1 ≤ S.card) :
    (∀ x ∈ S, In res x) ∧ ∀ x ∈ S, x ∉ vs := by
  induction vs generalizing rem with
  | nil =>
    simp only [explore, Option.some.injEq] at run
    subst res
    exact ⟨bits, by simp⟩
  | cons v more rec =>
    by_cases hb : In rem v
    · have hb' : rem.testBit v = true := hb
      simp only [explore, hb', if_true] at run
      split at run
      next h =>
        have absent : v ∉ S := by
          intro hv
          let T := S.erase v
          have incl : T ⊆ S := Finset.erase_subset _ _
          have bound := ih _ h T (fun i hi j hj hn => cl i (incl hi) j (incl hj) hn) (by
            intro i hi
            have aux := Finset.mem_erase.mp hi
            exact in_and.mpr ⟨bits i aux.2, cl v hv i aux.2 aux.1.symm⟩)
          have hs := Finset.card_erase_of_mem hv
          change T.card = S.card - 1 at hs
          omega
        have tail := rec _ run (by
          intro i hi
          exact (in_clear hb).mpr ⟨bits _ hi, fun e => absent (e ▸ hi)⟩)
        exact ⟨tail.1, fun i hi hc => (List.mem_cons.mp hc).elim (fun he => absent (he ▸ hi)) (tail.2 i hi)⟩
      next => contradiction
    · have hb' : rem.testBit v = false := Bool.eq_false_iff.mpr hb
      simp only [explore, hb', Bool.false_eq_true, ↓reduceIte] at run
      have tail := rec _ run bits
      exact ⟨tail.1, fun i hi hc => (List.mem_cons.mp hc).elim (fun he => hb (he ▸ bits _ hi)) (tail.2 i hi)⟩

private def searchColors (child : Nat → Bool) (adj : Nat → Nat) (need : Nat) :
    List (List Nat) → Nat → Bool
  | [], _ => true
  | cls :: more, rem =>
      if more.length + 1 < need then true
      else match explore child adj cls rem with
      | none => false
      | some next => searchColors child adj need more next

private theorem search_sound (child : Nat → Bool) (adj : Nat → Nat) (k : Nat)
    (ih : ∀ b, child b = true → ∀ S, Clique adj S → (∀ x ∈ S, In b x) → S.card < k)
    (cs : List (List Nat)) (rem : Nat) (run : searchColors child adj (k+1) cs rem = true)
    (S : Finset Nat) (cl : Clique adj S) (bits : ∀ x ∈ S, In rem x)
    (C : Coloring adj cs) (cover : ∀ x ∈ S, Covered cs x) : S.card < k+1 := by
  induction cs generalizing rem with
  | nil =>
    have h := coloring_card adj [] S C cl cover
    simp only [List.length_nil] at h
    omega
  | cons cls more rec =>
    by_cases hsize : more.length + 1 < k+1
    · exact (coloring_card adj (cls :: more) S C cl cover).trans_lt hsize
    · simp only [searchColors, if_neg hsize] at run
      split at run
      next => contradiction
      next res hres =>
        by_contra hn
        have hs := explore_sound child adj k ih cls rem res hres S cl bits (by omega)
        exact hn (rec _ run hs.1 (fun c hc => C _ (List.mem_cons_of_mem _ hc)) (by
          intro x hx
          obtain ⟨y, hy, hxy⟩ := cover x hx
          rcases List.mem_cons.mp hy with (rfl | hh)
          · exact (hs.2 x hx hxy).elim
          · exact ⟨y, hh, hxy⟩))

/-- `check adj fuel k candidates` certifies that candidates contain no `k`-clique. -/
def check (adj : Nat → Nat) (fuel : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, rem =>
      match color adj fuel fuel rem with
      | none => false
      | some cs => searchColors (check adj fuel k) adj (k+1) cs rem

theorem sound (adj : Nat → Nat) (fuel k rem : Nat) (run : check adj fuel k rem = true)
    (S : Finset Nat) (cl : Clique adj S) (bits : ∀ x ∈ S, In rem x) : S.card < k := by
  induction k generalizing rem S with
  | zero => contradiction
  | succ k ih =>
    change (match color adj fuel fuel rem with
      | none => false
      | some cs => searchColors (check adj fuel k) adj (k+1) cs rem) = true at run
    split at run
    next => contradiction
    next cs hc =>
      have good := color_sound adj fuel fuel rem cs hc
      exact search_sound _ _ _ ih cs rem run S cl bits good.1 (fun x hx => good.2 x (bits x hx))

/-- Check that a deterministic greedy coloring covers all the candidates
within the given number of classes. -/
def colorOnly (adj : Nat → Nat) (perClass classes rem : Nat) : Bool :=
  (color adj perClass classes rem).isSome

private theorem color_length (adj : Nat → Nat) (perClass fuel rem : Nat)
    (cs : List (List Nat)) (h : color adj perClass fuel rem = some cs) :
    cs.length ≤ fuel := by
  induction fuel generalizing rem cs with
  | zero =>
    by_cases hz : rem = 0 <;> simp_all [color]
  | succ f ih =>
    by_cases hz : rem = 0
    · simp_all [color]
    · simp only [color, if_neg hz] at h
      obtain ⟨pre,hpre,rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using Nat.succ_le_succ (ih _ _ hpre)

theorem colorOnly_sound (adj : Nat → Nat) (perClass k rem : Nat)
    (h : colorOnly adj perClass k rem = true) (S : Finset Nat) (cl : Clique adj S)
    (incl : ∀ x ∈ S, In rem x) : S.card ≤ k := by
  obtain ⟨cs,hcs⟩ := Option.isSome_iff_exists.mp h
  have hc := color_sound adj perClass k rem cs hcs
  exact (coloring_card adj cs S hc.1 cl (fun v hv => hc.2 v (incl v hv))).trans
    (color_length adj perClass k rem cs hcs)

/-- Compute only the residual candidates of one greedy class. -/
private def stripClass (adj : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, rem => rem
  | fuel+1, avail, rem =>
    if avail = 0 then rem else
      let v := fastLog avail
      let bit := 1 <<< v
      let keep := avail ^^^ bit
      stripClass adj fuel (keep ^^^ (keep &&& adj v)) (rem ^^^ bit)

private theorem stripClass_eq (adj : Nat → Nat) (fuel avail rem : Nat) :
    stripClass adj fuel avail rem = (selectClass adj fuel avail rem).2 := by
  induction fuel generalizing avail rem with
  | zero => rfl
  | succ fuel ih =>
    simp only [stripClass,selectClass]
    split
    · simp_all
    · simp only [clear,without,Nat.shiftLeft_eq,Nat.one_mul,ih]

/-- Test the same greedy coloring by discarding each class once it is complete. -/
def colorOnlyFast (adj : Nat → Nat) (perClass : Nat) : Nat → Nat → Bool
  | 0, rem => rem == 0
  | n+1, rem =>
    if rem = 0 then true else colorOnlyFast adj perClass n (stripClass adj perClass rem rem)

private theorem colorOnlyFast_eq (adj : Nat → Nat) (perClass n rem : Nat) :
    colorOnlyFast adj perClass n rem = colorOnly adj perClass n rem := by
  induction n generalizing rem with
  | zero => by_cases h : rem = 0 <;> simp [h,colorOnlyFast,colorOnly,color]
  | succ n ih =>
    by_cases h : rem = 0
    · simp [h,colorOnlyFast,colorOnly,color]
    · simp only [colorOnlyFast,colorOnly,color,if_neg h,stripClass_eq,ih,Option.isSome_map]

theorem colorOnlyFast_sound (adj : Nat → Nat) (perClass k rem : Nat)
    (h : colorOnlyFast adj perClass k rem = true) (S : Finset Nat) (cl : Clique adj S)
    (incl : ∀ x ∈ S, In rem x) : S.card ≤ k :=
  colorOnly_sound adj perClass k rem ((colorOnlyFast_eq adj perClass k rem) ▸ h) S cl incl

end Lean214.Graph144.CliqueCheck


-- Source module: Graph144Masks
namespace Lean214.Graph144

open CliqueCheck

/-- A signed vertex has the canonical dense index `2 * group + socket`. -/
def signedCode {G : ℕ} [NeZero G] (v : ZMod G × Bool) : Nat :=
  2 * v.1.val + v.2.toNat

theorem signedCode_lt {G : ℕ} [NeZero G] (v : ZMod G × Bool) : signedCode v < 2 * G := by
  have h := ZMod.val_lt v.1
  have b := Bool.toNat_lt v.2
  unfold signedCode
  omega

theorem signedCode_inj {G : ℕ} [NeZero G] : Function.Injective (signedCode : ZMod G × Bool → Nat) := by
  intro x y h
  have bx := Bool.toNat_lt x.2
  have by' := Bool.toNat_lt y.2
  change 2*x.1.val+x.2.toNat = 2*y.1.val+y.2.toNat at h
  apply Prod.ext
  · exact ZMod.val_injective G (by omega)
  · have bits : x.2.toNat = y.2.toNat := by omega
    have fromNat (b : Bool) : (b.toNat == 1) = b := by cases b <;> rfl
    rw [← fromNat x.2, ← fromNat y.2, bits]

/-- Rotate a width-`n` bitset left by `k` places. -/
def rotate (n k b : Nat) : Nat := 2^k * (b % 2^(n-k)) + b / 2^(n-k)

theorem rotate_bit {n k b j : Nat} (hb : b < 2^n) (hk : k ≤ n) (hj : j < n) :
    (rotate n k b).testBit j = b.testBit (if j < k then j + n - k else j-k) := by
  have hrest : b / 2^(n-k) < 2^k := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [Nat.mul_comm, Nat.pow_sub_mul_pow _ hk]
    exact hb
  unfold rotate
  rw [Nat.testBit_two_pow_mul_add _ hrest, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  split
  next h => rw [show j+(n-k)=j+n-k by omega]
  next h => simp [show j-k<n-k by omega]

theorem val_sub_cases {G : ℕ} [NeZero G] (x y : ZMod G) :
    (y-x).val = if y.val < x.val then y.val+G-x.val else y.val-x.val := by
  split
  next ht =>
    have hn : x ≠ y := by intro e; rw [e] at ht; omega
    let hf : NeZero (x-y) := ⟨sub_ne_zero.mpr hn⟩
    rw [← neg_sub, ZMod.val_neg_of_ne_zero, ZMod.val_sub (by omega)]
    have hx := ZMod.val_lt x
    omega
  next h => apply ZMod.val_sub (by omega)

theorem rotate_signed {G : ℕ} [NeZero G] (x : ZMod G) (v : ZMod G × Bool) {b : Nat}
    (hb : b < 2^(2*G)) :
    (rotate (2*G) (2*x.val) b).testBit (signedCode v) = b.testBit (signedCode (v.1-x,v.2)) := by
  have hx := ZMod.val_lt x
  have hv := signedCode_lt v
  have hs := Bool.toNat_lt v.2
  rw [rotate_bit hb (by omega) hv, signedCode, signedCode, val_sub_cases]
  dsimp only
  by_cases h : v.1.val < x.val
  · rw [if_pos h, if_pos (by omega)]
    congr 1
    omega
  · rw [if_neg h, if_neg (by omega)]
    congr 1
    omega

/-- Three bitsets at the origin determine every adjacency and source-neighbor
row by rotation. The bound and correspondence are checked independently. -/
structure Masks {G : ℕ} [NeZero G] (g : Signed G) where
  base : Bool → Nat
  target : Nat
  base_lt : ∀ b, base b < 2^(2*G)
  target_lt : target < 2^(2*G)
  base_eq : ∀ b v, In (base b) (signedCode v) ↔ g.linked (0,b) v
  target_eq : ∀ v, In target (signedCode v) ↔ g.label v.1 = some v.2

namespace Masks

variable {G : ℕ} [NeZero G] {g : Signed G} (M : Masks g)

def adj (i : Nat) : Nat :=
  rotate (2*G) (2*(i/2 % G)) (M.base (i % 2 = 1))

def source (x : ZMod G) : Nat := rotate (2*G) (2*x.val) M.target

theorem adj_code (v : ZMod G × Bool) : M.adj (signedCode v) =
    rotate (2*G) (2*v.1.val) (M.base v.2) := by
  have ht := Bool.toNat_lt v.2
  have hv := ZMod.val_lt v.1
  have h1 : signedCode v / 2 = v.1.val := by unfold signedCode; omega
  have h2 : decide (signedCode v % 2 = 1) = v.2 := by
    rcases v with ⟨a,b⟩
    cases b <;> simp [signedCode]
  unfold adj
  rw [h1, Nat.mod_eq_of_lt hv, h2]

theorem adj_iff (x y : ZMod G × Bool) : In (M.adj (signedCode x)) (signedCode y) ↔ g.linked x y := by
  rw [adj_code, In, rotate_signed _ _ (M.base_lt x.2), ← In, M.base_eq]
  have he : 0 - (y.1 - x.1) = x.1 - y.1 := by rw [zero_sub, neg_sub]
  simp [Signed.linked, he]

theorem source_iff (x : ZMod G) (y : ZMod G × Bool) :
    In (M.source x) (signedCode y) ↔ g.label (y.1-x) = some y.2 := by
  rw [source, In, rotate_signed _ _ M.target_lt, ← In, M.target_eq]

theorem clique_of_coherent {S : Finset (ZMod G × Bool)} (h : g.coherent S) :
    Clique M.adj (S.image signedCode) := by
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact (M.adj_iff a b).mpr (h a ha b hb (fun eq => ne (congrArg signedCode eq)))

theorem cap_of_run {S : Finset (ZMod G × Bool)} (h : g.coherent S) {bits need fuel : Nat}
    (run : check M.adj fuel need bits = true) (below : ∀ x ∈ S, In bits (signedCode x)) :
    S.card < need := by
  have b := sound M.adj fuel need bits run (S.image signedCode) (M.clique_of_coherent h) (by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact below v hv)
  rwa [Finset.card_image_of_injective _ signedCode_inj] at b

end Masks

end Lean214.Graph144


-- Source module: Graph144Raw
namespace Lean214.Graph144

open CliqueCheck

/-- Binary digit access by reducing a quotient modulo two. -/
def digit (bits i : Nat) : Bool := decide (bits / 2^i % 2 = 1)

theorem digit_eq (bits i : Nat) : digit bits i = bits.testBit i := by
  simp [digit, Nat.testBit_eq_decide_div_mod_eq]

/-- A finite presentation records the three adjacency masks rooted at group zero. -/
structure Raw where
  target : Nat
  baseZero : Nat
  baseOne : Nat

def Raw.base (raw : Raw) (b : Bool) : Nat := if b then raw.baseOne else raw.baseZero

def Raw.tag (raw : Raw) (i : Nat) : Option Bool :=
  if digit raw.target (2*i) then some false else
    if digit raw.target (2*i+1) then some true else none

def Raw.flipOK (raw : Raw) (G : Nat) : Prop :=
  ∀ d : Fin G, d.val = 0 ∨ (raw.tag d.val).isSome = !(raw.tag (G-d.val)).isSome

def Raw.degreeOK (raw : Raw) (G : Nat) : Prop :=
  ((Finset.univ : Finset (Fin G)).filter (fun d => (raw.tag d.val).isSome)).card = (G-1)/2

def Raw.baseOK (raw : Raw) (G : Nat) : Prop :=
  ∀ d : Fin G, ∀ a b : Bool, digit (raw.base a) (2*d.val+b.toNat) =
    decide (raw.tag d.val = some b ∨ raw.tag (if d.val = 0 then 0 else G-d.val) = some a)

def Raw.targetOK (raw : Raw) (G : Nat) : Prop :=
  ∀ d : Fin G, ∀ b : Bool, digit raw.target (2*d.val+b.toNat) = decide (raw.tag d.val = some b)

instance (raw : Raw) (G : Nat) : Decidable (raw.flipOK G) := by unfold Raw.flipOK; infer_instance
instance (raw : Raw) (G : Nat) : Decidable (raw.degreeOK G) := by unfold Raw.degreeOK; infer_instance
instance (raw : Raw) (G : Nat) : Decidable (raw.baseOK G) := by unfold Raw.baseOK; infer_instance
instance (raw : Raw) (G : Nat) : Decidable (raw.targetOK G) := by unfold Raw.targetOK; infer_instance

private theorem val_neg_cases {G : Nat} [NeZero G] (v : ZMod G) :
    (-v).val = if v.val = 0 then 0 else G-v.val := by
  split
  next h =>
    have hv : v = 0 := ZMod.val_injective G (by simpa only [ZMod.val_zero] using h)
    simp [hv]
  next h =>
    let hv : NeZero v := ⟨fun eq => h (eq ▸ ZMod.val_zero)⟩
    exact ZMod.val_neg_of_ne_zero v

def Raw.signed {G : Nat} [NeZero G] (raw : Raw)
    (zero : raw.tag 0 = none) (flip : raw.flipOK G) (degree : raw.degreeOK G) : Signed G where
  label d := raw.tag d.val
  label_zero := by simpa only [ZMod.val_zero] using zero
  label_isSome_flip := by
    intro d hd
    have hn : d.val ≠ 0 := fun he => hd (ZMod.val_injective G (by simpa using he))
    rw [val_neg_cases, if_neg hn]
    exact (flip ⟨d.val, ZMod.val_lt d⟩).resolve_left hn
  label_degree := by
    rw [← degree]
    symm
    apply Finset.card_equiv (ZMod.finEquiv G).toEquiv
    intro a
    have he : (ZMod.finEquiv G a).val = a.val := by
      cases G with
      | zero => exact (Fin.elim0 a)
      | succ G => rfl
    simp [he]

def Raw.masks {G : Nat} [NeZero G] (raw : Raw) {z : raw.tag 0 = none} {f : raw.flipOK G} {d : raw.degreeOK G}
    (small : ∀ a, raw.base a < 2^(2*G)) (target : raw.target < 2^(2*G))
    (base : raw.baseOK G) (tar : raw.targetOK G) : Masks (raw.signed z f d) where
  base := raw.base
  target := raw.target
  base_lt := small
  target_lt := target
  base_eq := by
    intro b v
    have h := base ⟨v.1.val, ZMod.val_lt v.1⟩ b v.2
    rw [digit_eq] at h
    unfold In signedCode Signed.linked
    simp only [sub_zero, zero_sub, Raw.signed, val_neg_cases]
    rw [h]
    exact decide_eq_true_iff
  target_eq := by
    intro v
    have h := tar ⟨v.1.val, ZMod.val_lt v.1⟩ v.2
    rw [digit_eq] at h
    unfold In signedCode Raw.signed
    rw [h]
    exact decide_eq_true_iff

end Lean214.Graph144


-- Source module: Graph144Concrete
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def raw181 : Raw := ⟨0x26228462021862221a009a018654164024102a0129421112401150192825402800825005a012120421510842200, 0x2622b46efe1b62e2da0f9af18654167f241ceafde972ddd27c1d5019eb2573ebf38e50c5a0d21234e1513b42230, 0x26ee876202d86e2e1af09a0db657d640e7d32a01294e111e43d15fd928e54c280cb25f35af1edec72d5dc87eecc⟩

def signed181 : Signed 181 := raw181.signed (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

def masks181 : Masks signed181 := raw181.masks (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Lean214.Graph144


-- Source module: Graph144Symmetry
namespace Lean214.Graph144

open CliqueCheck

variable {G : ℕ} [NeZero G] {g : Signed G}

/-- Multiplication by a unit preserving the labels normalizes one nonzero
displacement to a specified orbit representative. -/
structure Orbits (g : Signed G) where
  reps : Finset (ZMod G)
  normalize : ∀ d, d ≠ 0 → ∃ a b : ZMod G, b*a = 1 ∧
    (∀ x, g.label (a*x) = g.label x) ∧ a*d ∈ reps

private def relabel (a x v : ZMod G) : ZMod G := a*(v-x)

private theorem relabel_inj {a b x : ZMod G} (h : b*a = 1) : Function.Injective (relabel a x) := by
  intro u v eq
  have hx := congrArg (b * ·) eq
  simp only [relabel, ← mul_assoc, h, one_mul] at hx
  exact sub_left_inj.mp hx

private theorem relabel_diff {a x u v : ZMod G} : relabel a x u - relabel a x v = a*(u-v) := by
  simp only [relabel, ← mul_sub]
  ring_nf

private def socketMap (a x : ZMod G) (v : ZMod G × Bool) : ZMod G × Bool := (relabel a x v.1, v.2)

private theorem socketMap_inj {a b x : ZMod G} (h : b*a = 1) : Function.Injective (socketMap a x) := by
  intro u v eq
  apply Prod.ext
  · exact relabel_inj h (congrArg Prod.fst eq)
  · have hsocket : (socketMap a x u).2 = (socketMap a x v).2 := congrArg Prod.snd eq
    exact hsocket

private theorem socketMap_origin {a x : ZMod G} {b : Bool} : socketMap a x (x,b) = (0,b) := by
  simp [socketMap, relabel]

private theorem map_coherent {S : Finset (ZMod G × Bool)} (h : g.coherent S)
    {a x : ZMod G} (pres : ∀ d, g.label (a*d) = g.label d) : g.coherent (S.image (socketMap a x)) := by
  intro u hu v hv ne
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  have hne : i ≠ j := fun eq => ne (congrArg (socketMap a x) eq)
  simpa [Signed.linked, socketMap, relabel_diff, pres] using h i hi j hj hne

private theorem map_sourced {X : Finset (ZMod G)} {S : Finset (ZMod G × Bool)} (h : g.sourced X S)
    {a x : ZMod G} (pres : ∀ d, g.label (a*d) = g.label d) :
    g.sourced (X.image (relabel a x)) (S.image (socketMap a x)) := by
  intro u hu v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  simpa [socketMap, relabel_diff, pres] using h i hi j hj

/-- A sound checker may use any exact representation of the signed graph. -/
def Masks.CheckerSound (M : Masks g) (test : Nat → Nat → Bool) : Prop :=
  ∀ (S : Finset (ZMod G × Bool)) (bits need : Nat),
    g.coherent S → test need bits = true → (∀ x ∈ S, In bits (signedCode x)) → S.card < need

private theorem in_inter {t u i : Nat} : In (t &&& u) i ↔ In t i ∧ In u i := by
  simp only [In, Nat.testBit_and, Bool.and_eq_true]

/-- Ordinary cap verification needs only pairs through group zero, with the
other group in an orbit representative. -/
theorem coherentCap (M : Masks g) (O : Orbits g) (K : Nat) {test : Nat → Nat → Bool} (sound : M.CheckerSound test)
    (run : ∀ (a b : Bool) (z : ZMod G), z ∈ O.reps → g.linked (0,a) (z,b) →
      test (K-1) (M.adj (signedCode ((0 : ZMod G),a)) &&& M.adj (signedCode (z,b))) = true)
    {S : Finset (ZMod G × Bool)} (hs : g.coherent S) (hK : 1 ≤ K) : S.card ≤ K := by
  by_contra! hbig
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have group_ne := g.linked_groups_ne (hs u hu v hv ne)
  obtain ⟨a,b,unit,pres,rep⟩ := O.normalize (v.1-u.1) (sub_ne_zero.mpr (Ne.symm group_ne))
  let f := socketMap a u.1
  let T := S.image f
  have hc := map_coherent hs pres (a:=a) (x:=u.1)
  have cardT : T.card = S.card := Finset.card_image_of_injective _ (socketMap_inj unit)
  have uT : f u ∈ T := Finset.mem_image_of_mem f hu
  have vT : f v ∈ T := Finset.mem_image_of_mem f hv
  have neT : f u ≠ f v := fun fne => ne ((socketMap_inj unit) fne)
  have uz : f u = (0,u.2) := by rcases u with ⟨x,s⟩; exact socketMap_origin
  have vv : f v = (a*(v.1-u.1),v.2) := rfl
  have lr : g.linked (0,u.2) (a*(v.1-u.1),v.2) := by rw [← uz, ← vv]; exact hc _ uT _ vT neT
  let U := (T.erase (f u)).erase (f v)
  have Ub : ∀ x ∈ U, In (M.adj (signedCode ((0 : ZMod G),u.2)) &&& M.adj (signedCode (a*(v.1-u.1),v.2))) (signedCode x) := by
    intro x hx
    obtain ⟨noV,noU,xT⟩ := (Finset.mem_erase.mp hx).imp id Finset.mem_erase.mp
    rw [in_inter, ←uz, ←vv, M.adj_iff, M.adj_iff]
    exact ⟨hc _ uT _ xT noU.symm, hc _ vT _ xT noV.symm⟩
  have hm : g.coherent U := fun x hx y hy neq =>
    hc x ((Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2) y ((Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2) neq
  have cap := sound U _ _ hm (run u.2 v.2 _ rep lr) Ub
  have cardU : U.card = T.card - 1 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨neT.symm,vT⟩), Finset.card_erase_of_mem uT]
  omega

/-- A single source is moved to zero, and one clique vertex is fixed by its
orbit. -/
theorem sourceCap1 (M : Masks g) (O : Orbits g) (K : Nat) {test : Nat → Nat → Bool} (sound : M.CheckerSound test)
    (run : ∀ (z : ZMod G) (b : Bool), z ∈ O.reps → g.label z = some b →
      test K (M.source 0 &&& M.adj (signedCode (z,b))) = true)
    {S : Finset (ZMod G × Bool)} {X : Finset (ZMod G)} (hs : g.coherent S) (src : g.sourced X S)
    (nonempty : X.Nonempty) : S.card ≤ K := by
  by_contra! hbig
  obtain ⟨u,hu⟩ := nonempty
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have lb := src u hu v hv
  have group_ne : v.1-u ≠ 0 := by intro eq; simp [eq,g.label_zero] at lb
  obtain ⟨a,b,unit,pres,rep⟩ := O.normalize (v.1-u) group_ne
  let f := socketMap a u
  let T := S.image f
  have hc := map_coherent hs pres (a:=a) (x:=u)
  have hcSrc := map_sourced src pres (a:=a) (x:=u)
  have cardT : T.card = S.card := Finset.card_image_of_injective _ (socketMap_inj unit)
  have uT : (0 : ZMod G) ∈ X.image (relabel a u) := by
    simpa [relabel] using Finset.mem_image_of_mem (relabel a u) hu
  have vT : f v ∈ T := Finset.mem_image_of_mem f hv
  have vv : f v = (a*(v.1-u),v.2) := rfl
  have lr : g.label (a*(v.1-u)) = some v.2 := (pres _).trans lb
  let U := T.erase (f v)
  have Ub : ∀ x ∈ U, In (M.source 0 &&& M.adj (signedCode (a*(v.1-u),v.2))) (signedCode x) := by
    intro x hx
    obtain ⟨noV,xT⟩ := Finset.mem_erase.mp hx
    rw [in_inter, ←vv, M.source_iff, M.adj_iff]
    exact ⟨hcSrc 0 uT x xT, hc _ vT _ xT noV.symm⟩
  have hm : g.coherent U := fun x hx y hy neq => hc x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 neq
  have cap := sound U _ _ hm (run _ _ rep lr) Ub
  have cardU : U.card = T.card - 1 := Finset.card_erase_of_mem vT
  omega

/-- Two sources are translated and scaled to zero and a representative. -/
theorem sourceCap2 (M : Masks g) (O : Orbits g) (K : Nat) {test : Nat → Nat → Bool} (sound : M.CheckerSound test)
    (run : ∀ (z : ZMod G), z ∈ O.reps →
      test (K+1) (M.source 0 &&& M.source z) = true)
    {S : Finset (ZMod G × Bool)} {X : Finset (ZMod G)} (hs : g.coherent S) (src : g.sourced X S)
    (sz : 2 ≤ X.card) : S.card ≤ K := by
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
  obtain ⟨a,b,unit,pres,rep⟩ := O.normalize (v-u) (sub_ne_zero.mpr (Ne.symm ne))
  let f := socketMap a u
  let T := S.image f
  have cardT : T.card = S.card := Finset.card_image_of_injective _ (socketMap_inj unit)
  have hc := map_coherent hs pres (a:=a) (x:=u)
  have hcSrc := map_sourced src pres (a:=a) (x:=u)
  have uT : (0 : ZMod G) ∈ X.image (relabel a u) := by
    simpa [relabel] using Finset.mem_image_of_mem (relabel a u) hu
  have vT : a*(v-u) ∈ X.image (relabel a u) := Finset.mem_image_of_mem (relabel a u) hv
  have h := sound T _ _ hc (run _ rep) (by
    intro x hx
    rw [in_inter, M.source_iff, M.source_iff]
    exact ⟨hcSrc 0 uT x hx, hcSrc _ vT x hx⟩)
  change T.card < K+1 at h
  omega

/-- For three sources, the third source ranges over the remaining groups after
anchoring the first two to zero and a representative. -/
theorem sourceCap3 (M : Masks g) (O : Orbits g) (K : Nat) {test : Nat → Nat → Bool} (sound : M.CheckerSound test)
    (run : ∀ (z w : ZMod G), z ∈ O.reps → w ≠ 0 → w ≠ z →
      test (K+1) (M.source 0 &&& M.source z &&& M.source w) = true)
    {S : Finset (ZMod G × Bool)} {X : Finset (ZMod G)} (hs : g.coherent S) (src : g.sourced X S)
    (sz : 3 ≤ X.card) : S.card ≤ K := by
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
  have hx : 0 < ((X.erase u).erase v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,hv⟩), Finset.card_erase_of_mem hu]
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hx
  obtain ⟨nwv,nwu,hw⟩ := (Finset.mem_erase.mp hw).imp id Finset.mem_erase.mp
  obtain ⟨a,b,unit,pres,rep⟩ := O.normalize (v-u) (sub_ne_zero.mpr (Ne.symm ne))
  let f := socketMap a u
  let T := S.image f
  have cardT : T.card = S.card := Finset.card_image_of_injective _ (socketMap_inj unit)
  have hc := map_coherent hs pres (a:=a) (x:=u)
  have hcSrc := map_sourced src pres (a:=a) (x:=u)
  have uT : (0 : ZMod G) ∈ X.image (relabel a u) := by
    simpa [relabel] using Finset.mem_image_of_mem (relabel a u) hu
  have vT : a*(v-u) ∈ X.image (relabel a u) := Finset.mem_image_of_mem (relabel a u) hv
  have wT : a*(w-u) ∈ X.image (relabel a u) := Finset.mem_image_of_mem (relabel a u) hw
  have h1 : a*(w-u) ≠ 0 := by
    intro he
    apply nwu
    exact relabel_inj unit (show relabel a u w = relabel a u u by simpa [relabel] using he)
  have h2 : a*(w-u) ≠ a*(v-u) := by
    intro he
    exact nwv (relabel_inj unit he)
  have h := sound T _ _ hc (run _ _ rep h1 h2) (by
    intro x hx
    rw [in_inter, in_inter, M.source_iff, M.source_iff, M.source_iff]
    exact ⟨⟨hcSrc 0 uT x hx, hcSrc _ vT x hx⟩, hcSrc _ wT x hx⟩)
  change T.card < K+1 at h
  omega

end Lean214.Graph144


-- Source module: Graph144OrbitData
namespace Lean214.Graph144

open CliqueCheck

variable {G : ℕ} [NeZero G]

instance (g : Signed G) (x y : ZMod G × Bool) : Decidable (g.linked x y) :=
  inferInstanceAs (Decidable (g.label (y.1-x.1) = some y.2 ∨ g.label (x.1-y.1) = some x.2))

/-- An orbit table supplies one exponent of a label-preserving generator for
 each displacement. The result is verified on the complete finite domain. -/
def makeOrbits (g : Signed G) (reps : Finset (ZMod G))
    (u v : ZMod G) (exponent : ZMod G → Nat) (inverse : v*u=1)
    (pres : ∀ x, g.label (u*x) = g.label x)
    (table : ∀ x, x=0 ∨ u^exponent x*x ∈ reps) : Orbits g where
  reps := reps
  normalize x h := by
    let n := exponent x
    have hp : ∀ n : Nat, ∀ t, g.label (u^n*t) = g.label t := by
      intro k t
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_assoc, pres, ih]
    exact ⟨u^n,v^n,by rw [← mul_pow,inverse,one_pow],hp n,(table x).resolve_left h⟩

def ordinaryOK {g : Signed G} (M : Masks g) (O : Orbits g) (K : Nat) : Prop :=
  ∀ z : ZMod G, ∀ a b : Bool, z ∈ O.reps → g.linked (0,a) (z,b) →
    check M.adj (2*G) (K-1) (M.adj (signedCode ((0 : ZMod G),a)) &&& M.adj (signedCode (z,b))) = true

def firstOK {g : Signed G} (M : Masks g) (O : Orbits g) (K : Nat) : Prop :=
  ∀ z : ZMod G, ∀ b : Bool, z ∈ O.reps → g.label z = some b →
    check M.adj (2*G) K (M.source 0 &&& M.adj (signedCode (z,b))) = true

def secondOK {g : Signed G} (M : Masks g) (O : Orbits g) (K : Nat) : Prop :=
  ∀ z : ZMod G, z ∈ O.reps → check M.adj (2*G) (K+1) (M.source 0 &&& M.source z) = true

def thirdOK {g : Signed G} (M : Masks g) (O : Orbits g) (K : Nat) : Prop :=
  ∀ z w : ZMod G, z ∈ O.reps → w ≠ 0 → w ≠ z →
    check M.adj (2*G) (K+1) (M.source 0 &&& M.source z &&& M.source w) = true

instance {g : Signed G} (M : Masks g) (O : Orbits g) (K : Nat) : Decidable (ordinaryOK M O K) := by
  unfold ordinaryOK
  infer_instance
instance {g : Signed G} (M : Masks g) (O : Orbits g) (K : Nat) : Decidable (firstOK M O K) := by
  unfold firstOK
  infer_instance
instance {g : Signed G} (M : Masks g) (O : Orbits g) (K : Nat) : Decidable (secondOK M O K) := by
  unfold secondOK
  infer_instance
instance {g : Signed G} (M : Masks g) (O : Orbits g) (K : Nat) : Decidable (thirdOK M O K) := by
  unfold thirdOK
  infer_instance

end Lean214.Graph144


-- Source module: Graph144Orbits
namespace Lean214.Graph144
open CliqueCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def exponent181 : Array Nat := #[0, 0, 0, 0, 0, 14, 0, 0, 7, 0, 14, 10, 0, 12, 11, 14, 3, 0, 0, 5, 14, 0, 2, 5, 7, 13, 12, 7, 11, 2, 14, 11, 3, 10, 5, 14, 0, 1, 1, 12, 6, 8, 3, 6, 13, 14, 5, 8, 10, 4, 13, 9, 12, 4, 7, 9, 11, 5, 2, 9, 14, 8, 7, 13, 3, 11, 2, 7, 5, 12, 10, 3, 5, 1, 8, 13, 1, 6, 12, 11, 2, 7, 11, 5, 3, 14, 6, 2, 13, 6, 14, 12, 10, 11, 8, 4, 10, 7, 9, 10, 13, 8, 5, 10, 4, 14, 4, 10, 7, 1, 1, 1, 1, 3, 8, 4, 2, 4, 9, 13, 6, 8, 8, 6, 7, 12, 3, 11, 8, 6, 11, 2, 5, 9, 12, 6, 5, 4, 12, 2, 10, 8, 3, 7, 10, 1, 1, 11, 4, 1, 13, 12, 1, 9, 6, 10, 12, 9, 3, 4, 2, 8, 7, 13, 11, 9, 5, 2, 3, 9, 4, 3, 6, 9, 2, 13, 13, 9, 6, 4, 14]

def orbits181 : Orbits signed181 :=
  makeOrbits signed181 {1, 2, 3, 4, 6, 7, 9, 12, 17, 18, 21, 36} 5 145
    (fun d => exponent181[d.val]!) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Lean214.Graph144


-- Source module: Graph144Trace
namespace Lean214.Graph144.Trace

open CliqueCheck

/-- Untrusted branch and coloring data packed in 10-bit words. -/
structure Stream where
  buffer : Nat
  remaining : Nat
  blocks : List Nat

def start (blocks : List Nat) : Stream := ⟨0,0,blocks⟩

private def next : Stream → Option (Nat × Stream)
  | ⟨_,0,[]⟩ => none
  | ⟨_,0,b::bs⟩ => some (b % 1024, ⟨b/1024,31,bs⟩)
  | ⟨b,k+1,bs⟩ => some (b % 1024, ⟨b/1024,k,bs⟩)

private def Independent (adj : Nat → Nat) (bits : Nat) : Prop :=
  ∀ x, In bits x → ∀ y, In bits y → x ≠ y → ¬In (adj x) y ∨ ¬In (adj y) x

private theorem zero_independent (adj : Nat → Nat) : Independent adj 0 := by
  intro x hx
  simp [In] at hx

private theorem union_bit {a b x : Nat} : In (a ||| b) x ↔ In a x ∨ In b x := by
  simp [In,Nat.testBit_or,Bool.or_eq_true]

private theorem and_bit {a b x : Nat} : In (a &&& b) x ↔ In a x ∧ In b x := by
  simp [In,Nat.testBit_and,Bool.and_eq_true]

private theorem add_bit {a b x : Nat} : In (a ||| 2^b) x ↔ In a x ∨ x=b := by
  rw [union_bit]
  simp only [In, Nat.testBit_two_pow, decide_eq_true_eq]
  exact or_congr_right eq_comm

private theorem erase_bit {a b x : Nat} (h : In a b) :
    In (a ^^^ 2^b) x ↔ In a x ∧ x ≠ b := by
  by_cases he : x=b
  · subst x
    have hh : a.testBit b = true := h
    simp [In,Nat.testBit_xor,hh]
  · simp [In,Nat.testBit_xor,he,Ne.symm he]

private theorem add_independent (adj : Nat → Nat) {bits v : Nat}
    (ind : Independent adj bits) (none : bits &&& adj v = 0) : Independent adj (bits ||| 2^v) := by
  intro x hx y hy ne
  have noOld {i : Nat} (hi : In bits i) : ¬In (adj v) i := by
    intro h
    have ro := and_bit.mpr ⟨hi,h⟩
    simp [none,In] at ro
  have allX := add_bit.mp hx
  have allY := add_bit.mp hy
  rcases allX with oldX | eqX <;> rcases allY with oldY | eqY
  · exact ind _ oldX _ oldY ne
  · subst y; exact Or.inr (noOld oldX)
  · subst x; exact Or.inl (noOld oldY)
  · exact (ne (eqX.trans eqY.symm)).elim

private def readClass (adj : Nat → Nat) : Nat → Nat → Stream → Option (Nat × Stream)
  | 0, bits, s => some (bits,s)
  | n+1, bits, s => do
      let (v,s') ← next s
      if bits &&& adj v == 0 then readClass adj n (bits ||| 2^v) s' else none

private theorem readClass_sound (adj : Nat → Nat) (n bits : Nat) (s r : Stream) (out : Nat)
    (h : readClass adj n bits s = some (out,r)) (ind : Independent adj bits) : Independent adj out := by
  induction n generalizing bits s with
  | zero =>
    simp only [readClass,Option.some.injEq,Prod.mk.injEq] at h
    exact h.1 ▸ ind
  | succ n ih =>
    simp only [readClass] at h
    cases hn : next s with
    | none => simp [hn] at h
    | some x =>
      rcases x with ⟨v,s'⟩
      simp only [hn,Option.bind_eq_bind,Option.bind_some] at h
      split at h
      next hz => exact ih _ _ h (add_independent adj ind (beq_iff_eq.mp hz))
      next => contradiction

private def readColors (adj : Nat → Nat) : Nat → Stream → Option (List Nat × Stream)
  | 0, s => some ([],s)
  | n+1, s => do
      let (k,s') ← next s
      let (bits,s'') ← readClass adj k 0 s'
      let (tail,r) ← readColors adj n s''
      some (bits::tail,r)

private theorem readColors_sound (adj : Nat → Nat) (n : Nat) (s r : Stream) (colors : List Nat)
    (h : readColors adj n s = some (colors,r)) :
    colors.length = n ∧ ∀ bits ∈ colors, Independent adj bits := by
  induction n generalizing s colors with
  | zero =>
    simp only [readColors,Option.some.injEq,Prod.mk.injEq] at h
    simp [←h.1]
  | succ n ih =>
    simp only [readColors] at h
    cases h1 : next s with
    | none => simp [h1] at h
    | some a =>
      rcases a with ⟨k,s'⟩
      simp only [h1,Option.bind_eq_bind,Option.bind_some] at h
      cases h2 : readClass adj k 0 s' with
      | none => simp [h2] at h
      | some b =>
        rcases b with ⟨bits,s''⟩
        simp only [h2,Option.bind_some] at h
        cases h3 : readColors adj n s'' with
        | none => simp [h3] at h
        | some c =>
          rcases c with ⟨tail,sFinal⟩
          simp only [h3,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
          rcases h with ⟨rfl,rfl⟩
          have tailSound := ih _ _ h3
          refine ⟨by simp [tailSound.1],?_⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact readClass_sound adj k 0 s' s'' _ h2 (zero_independent adj)
          · exact tailSound.2 b hb

private def coverage : List Nat → Nat
  | [] => 0
  | x::xs => x ||| coverage xs

private theorem coverage_member {colors : List Nat} {v : Nat} (h : In (coverage colors) v) :
    ∃ bits ∈ colors, In bits v := by
  induction colors with
  | nil => simp [coverage,In] at h
  | cons b tail ih =>
    rcases union_bit.mp h with hx | hrest
    · exact ⟨b,by simp,hx⟩
    · obtain ⟨k,hk,ho⟩ := ih hrest
      exact ⟨k,List.mem_cons_of_mem _ hk,ho⟩

private theorem colorBound (adj : Nat → Nat) (S : Finset Nat) (cl : Clique adj S) (cs : List Nat)
    (ind : ∀ bits ∈ cs, Independent adj bits)
    (covered : ∀ v ∈ S, ∃ bits ∈ cs, In bits v) : S.card ≤ cs.length := by
  induction cs generalizing S with
  | nil =>
    by_contra hn
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<S.card by simpa only [List.length_nil,not_le] using hn)
    obtain ⟨_,hzero,_⟩ := covered x hx
    exact List.not_mem_nil hzero
  | cons b tail ih =>
    let B := S.filter fun v => b.testBit v = true
    let T := S \ B
    have tb : T ⊆ S := Finset.sdiff_subset
    have bsub : B ⊆ S := Finset.filter_subset _ _
    have hB : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxS,hxB⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyS,hyB⟩ := Finset.mem_filter.mp hy
      by_contra ne
      rcases ind _ (by simp) _ hxB _ hyB ne with h | h
      · exact h (cl x hxS y hyS ne)
      · exact h (cl y hyS x hxS (Ne.symm ne))
    have hT : T.card ≤ tail.length := by
      apply ih T
      · exact fun x hx y hy z => cl x (tb hx) y (tb hy) z
      · exact fun b hb => ind b (List.mem_cons_of_mem _ hb)
      · intro x hx
        obtain ⟨bits,hbits,active⟩ := covered x (tb hx)
        rcases List.mem_cons.mp hbits with rfl | hremain
        · exact ((Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨tb hx,active⟩)).elim
        · exact ⟨bits,hremain,active⟩
    have split := Finset.card_sdiff_add_card_eq_card bsub
    change T.card + B.card = S.card at split
    simp only [List.length_cons]
    omega

private def branches (child : Nat → Stream → Option Stream) (adj : Nat → Nat) :
    Nat → Nat → Stream → Option (Nat × Stream)
  | 0, rem, data => some (rem,data)
  | n+1, rem, data => do
      let (v,s) ← next data
      if rem.testBit v then
        let t ← child (rem &&& adj v) s
        branches child adj n (rem ^^^ 2^v) t
      else none

private theorem branches_sound (child : Nat → Stream → Option Stream) (adj : Nat → Nat) (k n rem rest : Nat)
    (s r : Stream) (S : Finset Nat) (cl : Clique adj S) (inside : ∀ x ∈ S, In rem x) (large : k+1 ≤ S.card)
    (ih : ∀ b data out, child b data = some out → ∀ T, Clique adj T → (∀ x ∈ T, In b x) → T.card < k)
    (h : branches child adj n rem s = some (rest,r)) : ∀ x ∈ S, In rest x := by
  induction n generalizing rem s with
  | zero =>
    simp only [branches,Option.some.injEq,Prod.mk.injEq] at h
    exact h.1 ▸ inside
  | succ n ind =>
    simp only [branches] at h
    cases hn : next s with
    | none => simp [hn] at h
    | some data =>
      rcases data with ⟨v,s₁⟩
      simp only [hn,Option.bind_eq_bind,Option.bind_some] at h
      split at h
      next on =>
        cases hc : child (rem &&& adj v) s₁ with
        | none => simp [hc] at h
        | some s₂ =>
          simp only [hc,Option.bind_some] at h
          have noV : v ∉ S := by
            intro hv
            let T := S.erase v
            have sub : T ⊆ S := Finset.erase_subset _ _
            have low := ih _ s₁ s₂ hc T (fun x hx y hy he => cl x (sub hx) y (sub hy) he) (by
              intro w hw
              obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hw
              exact and_bit.mpr ⟨inside w mem,cl _ hv _ mem ne.symm⟩)
            have cd : T.card = S.card-1 := Finset.card_erase_of_mem hv
            omega
          exact ind _ s₂ (fun x hx => (erase_bit on).mpr ⟨inside x hx,fun eq => noV (eq ▸ hx)⟩) h
      next => contradiction

/-- At a node, split off listed vertices, then color all remaining vertices
with fewer than the requested number of colors. -/
def verify (adj : Nat → Nat) : Nat → Nat → Stream → Option Stream
  | 0, _, _ => none
  | k+1, rem, data => do
      let (count,s) ← next data
      let (rest,s') ← branches (verify adj k) adj count rem s
      let (n,s'') ← next s'
      if n < k+1 then
        let (cs,result) ← readColors adj n s''
        if rest &&& coverage cs == rest then some result else none
      else none

theorem sound (adj : Nat → Nat) (k rem : Nat) (s r : Stream) (h : verify adj k rem s = some r)
    (S : Finset Nat) (cl : Clique adj S) (inside : ∀ x ∈ S, In rem x) : S.card < k := by
  induction k generalizing rem s r S with
  | zero => contradiction
  | succ k ih =>
    by_contra! large
    simp only [verify] at h
    cases h₁ : next s with
    | none => simp [h₁] at h
    | some a =>
      rcases a with ⟨count,s₁⟩
      simp only [h₁,Option.bind_eq_bind,Option.bind_some] at h
      cases h₂ : branches (verify adj k) adj count rem s₁ with
      | none => simp [h₂] at h
      | some b =>
        rcases b with ⟨rest,s₂⟩
        simp only [h₂,Option.bind_some] at h
        cases h₃ : next s₂ with
        | none => simp [h₃] at h
        | some c =>
          rcases c with ⟨n,s₃⟩
          simp only [h₃,Option.bind_some] at h
          split at h
          next nsmall =>
            cases h₄ : readColors adj n s₃ with
            | none => simp [h₄] at h
            | some d =>
              rcases d with ⟨cs,s₄⟩
              simp only [h₄,Option.bind_some] at h
              split at h
              next cover =>
                have cb := readColors_sound adj n s₃ s₄ cs h₄
                have active := branches_sound _ adj k count rem rest s₁ s₂ S cl inside large ih h₂
                have bound := colorBound adj S cl cs cb.2 (by
                  intro x hx
                  apply coverage_member
                  have hbits := active x hx
                  have eq : rest &&& coverage cs = rest := beq_iff_eq.mp cover
                  rw [←eq] at hbits
                  exact (and_bit.mp hbits).2)
                omega
              next => contradiction
          next => contradiction

def check (adj : Nat → Nat) (k rem : Nat) (blocks : List Nat) : Bool :=
  (verify adj k rem (start blocks)).isSome

theorem check_sound (adj : Nat → Nat) (k rem : Nat) (blocks : List Nat)
    (h : check adj k rem blocks = true) (S : Finset Nat) (cl : Clique adj S) (inside : ∀ x ∈ S, In rem x) : S.card < k := by
  obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp h
  exact sound adj k rem (start blocks) r h S cl inside

/-- Compact branch traces supply the split vertices and leave the terminal
independent-color cover to the checked deterministic coloring procedure. -/
def verifyShort (adj : Nat → Nat) (perClass : Nat) : Nat → Nat → Stream → Option Stream
  | 0, _, _ => none
  | k+1, rem, data => do
      let (count,s) ← next data
      let (rest,tail) ← branches (verifyShort adj perClass k) adj count rem s
      if CliqueCheck.colorOnlyFast adj perClass k rest then some tail else none

theorem soundShort (adj : Nat → Nat) (perClass k rem : Nat) (s r : Stream)
    (h : verifyShort adj perClass k rem s = some r)
    (S : Finset Nat) (cl : Clique adj S) (inside : ∀ x ∈ S, In rem x) : S.card < k := by
  induction k generalizing rem s r S with
  | zero => contradiction
  | succ k ih =>
    by_contra! large
    simp only [verifyShort] at h
    cases h₁ : next s with
    | none => simp [h₁] at h
    | some a =>
      rcases a with ⟨count,s₁⟩
      simp only [h₁,Option.bind_eq_bind,Option.bind_some] at h
      cases h₂ : branches (verifyShort adj perClass k) adj count rem s₁ with
      | none => simp [h₂] at h
      | some b =>
        rcases b with ⟨rest,s₂⟩
        simp only [h₂,Option.bind_some] at h
        split at h
        next hc =>
          have active := branches_sound _ adj k count rem rest s₁ s₂ S cl inside large ih h₂
          have cap := CliqueCheck.colorOnlyFast_sound adj perClass k rest hc S cl active
          omega
        next => contradiction

def checkShort (adj : Nat → Nat) (perClass k rem : Nat) (blocks : List Nat) : Bool :=
  (verifyShort adj perClass k rem (start blocks)).isSome

theorem checkShort_sound (adj : Nat → Nat) (perClass k rem : Nat) (blocks : List Nat)
    (h : checkShort adj perClass k rem blocks = true)
    (S : Finset Nat) (cl : Clique adj S) (inside : ∀ x ∈ S, In rem x) : S.card < k := by
  obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp h
  exact soundShort adj perClass k rem (start blocks) r h S cl inside

end Lean214.Graph144.Trace


-- Source module: Graph144TraceCaps
namespace Lean214.Graph144

open CliqueCheck

variable {G : Nat} [NeZero G] {g : Signed G}

/-- A verified finite subproblem, indexed by its clique size and candidate mask. -/
structure GraphRow (M : Masks g) where
  need : Nat
  bits : Nat
  sound : ∀ S : Finset (ZMod G × Bool), g.coherent S →
    (∀ x ∈ S, CliqueCheck.In bits (signedCode x)) → S.card < need

def GraphRow.ofTrace (M : Masks g) (k rem : Nat) (data : List Nat)
    (checked : Trace.check M.adj k rem data = true) : GraphRow M where
  need := k
  bits := rem
  sound := by
    intro S coherent below
    have cl := M.clique_of_coherent coherent
    have h := Trace.check_sound M.adj k rem data checked (S.image signedCode) cl (by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact below x hx)
    rwa [Finset.card_image_of_injective _ signedCode_inj] at h

def GraphRow.ofGreedy (M : Masks g) (k rem : Nat)
    (checked : check M.adj (2*G) k rem = true) : GraphRow M where
  need := k
  bits := rem
  sound := fun _ h => M.cap_of_run h checked

inductive GraphTable (M : Masks g)
  | empty
  | node (row : GraphRow M) (left right : GraphTable M)

def GraphTable.has {M : Masks g} (k rem : Nat) : GraphTable M → Bool
  | .empty => false
  | .node r l t =>
    if rem = r.bits ∧ k = r.need then true else
    if rem < r.bits ∨ (rem = r.bits ∧ k < r.need) then l.has k rem else t.has k rem

theorem GraphTable.sound {M : Masks g} (T : GraphTable M) : M.CheckerSound (fun k rem => T.has k rem) := by
  intro S rem k coh correct inside
  induction T with
  | empty => contradiction
  | node r l t ihl iht =>
    simp only [GraphTable.has] at correct
    split at correct
    next h => simpa [h.1,h.2] using r.sound S coh (by simpa [h.1] using inside)
    next => split at correct <;> first | exact ihl correct | exact iht correct

/-- The input cases for ordinary and sourced bounds depend on encoded group
rotations. Lookup dispatch is verified separately from the search itself. -/
def batchOrdinary {g : Signed G} (M : Masks g) (O : Orbits g) (T : GraphTable M) (K : Nat) : Prop :=
  ∀ z : ZMod G, ∀ a b : Bool, z ∈ O.reps → g.linked (0,a) (z,b) →
    T.has (K-1) (M.adj (signedCode ((0 : ZMod G),a)) &&& M.adj (signedCode (z,b))) = true

def batchFirst {g : Signed G} (M : Masks g) (O : Orbits g) (T : GraphTable M) (K : Nat) : Prop :=
  ∀ z : ZMod G, ∀ b : Bool, z ∈ O.reps → g.label z = some b →
    T.has K (M.source 0 &&& M.adj (signedCode (z,b))) = true

def batchSecond {g : Signed G} (M : Masks g) (O : Orbits g) (T : GraphTable M) (K : Nat) : Prop :=
  ∀ z : ZMod G, z ∈ O.reps → T.has (K+1) (M.source 0 &&& M.source z) = true

def batchThird {g : Signed G} (M : Masks g) (O : Orbits g) (T : GraphTable M) (K : Nat) : Prop :=
  ∀ z w : ZMod G, z ∈ O.reps → w ≠ 0 → w ≠ z →
    T.has (K+1) (M.source 0 &&& M.source z &&& M.source w) = true

instance {g : Signed G} (M : Masks g) (O : Orbits g) (T : GraphTable M) (K : Nat) : Decidable (batchOrdinary M O T K) := by
  unfold batchOrdinary; infer_instance
instance {g : Signed G} (M : Masks g) (O : Orbits g) (T : GraphTable M) (K : Nat) : Decidable (batchFirst M O T K) := by
  unfold batchFirst; infer_instance
instance {g : Signed G} (M : Masks g) (O : Orbits g) (T : GraphTable M) (K : Nat) : Decidable (batchSecond M O T K) := by
  unfold batchSecond; infer_instance
instance {g : Signed G} (M : Masks g) (O : Orbits g) (T : GraphTable M) (K : Nat) : Decidable (batchThird M O T K) := by
  unfold batchThird; infer_instance

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk00
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk00 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x10000008000008000000000000000000100000000 [0x2800121c6f0800300800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x20040000000000000000000000000000000 [0x891f80200400] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000001000002000 [0x7e004240340200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x48000000000000000000 [0x4e12c0200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000 [0x1240100400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000 [0xf40100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x0 [0x0] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x40000000020000002000 [0x4e004290340200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000 [0x1c40100400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000000000 [0x18c0100400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000008000000000100800200 [0x12c0105c011c4200240300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000000000 [0x2240100400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x8010008000000000000000000100000000 [0x1f00121c6f0800300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000010040000000000000000000 [0x21c581380300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8040000000000000000000000000000000 [0x21c011f80100800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000010000000000000000000000 [0x224011600100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000008000000001000000000 [0x890044b0900200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20010000000040000000000000000000000 [0x7c004891680200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x400000000020000000040000000000100000200 [0x26801138011c4200240300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x100020000000000000000000000001000000000 [0x26001224010900100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000000 [0x23c0100400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20040020000000000000000000400000000 [0x1f801224710880300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000400000000 [0x23c010880100800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x400000000000000040008000000000000000000 [0x268011680112c0100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x400000000000000040000000000000000800000 [0x5a0049a05c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x400000000020000000000000000000000000000 [0x9a1c40200400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x1000020000020000040040000000000000000000 [0x270011c4012245a1380300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x1000000000000000040000000000000000000000 [0x270011680100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x400800000020000000008000000000000800000 [0x23c0112c012687105c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x1000020000020000040000000000000400000000 [0x2700116801224710880300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000000008000000000000000400000000 [0xa0004630880200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000010000001000000000 [0xa0100020900100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000008000000000000000000000000000000000 [0x2800121c0100800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x1000000000000010008000000000000000000000000000 [0x2d0011f0011bc0100c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000010000000100000000 [0xb0100020800100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x20000000000200000000000000000000000000800000 [0xad0048105c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10001000000000000000000000000000100000000 [0x280900800300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000020000000000000000000000001000000000 [0xa0224020900100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000000000100000000 [0xad0800200400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000008250000000000000010000000000000000 [0x2b40121c01204011f87c1000301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000008040000000000000000000000000000000 [0x87004ad1f80200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20010000000040008000000000000000000000800000 [0x280012b47e0086f05c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x100000000800000000008000000000000000400000000 [0xb00048f004630880200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000000008000000000000000000000000000000000 [0xb021c0200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000200000000000000010000000000000000 [0x2c0811000300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000008010000000000000010000000000000000 [0xb021c7c1000400400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100010000000250000000000000000000000000800000 [0xa0004b01f0022047e05c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100010000000000008000000000010000000000000000 [0x280012c06f1000300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x120010000000040000000000000010000000100800000 [0x2c0ad008a0080021f84005c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x10004000000800000000000000000000000000000000000 [0xaa004b823c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x1100010000008000000000000000000000000000000000 [0xb4004a0004b021c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x1000000000008000000000000000000000000000000000 [0x2d00121c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x1000000000000040000000000000000000000000000000 [0xb41f80200400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x1020000000000000000000000000010000000000000000 [0xb42b4021000100800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000020000000000000000000000001000000000 [0x89004b80900200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000040000000000000000000001000000000 [0x7e004b80900200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000820000000000000000000000001000000000 [0x8f00489004b80900200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x4000000000000100000000000040008000000000000000000 [0x168013088c12c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000008000000000000000000000000000 [0x308011bc0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000010000000000000000000 [0xc21300200400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000100000000000000000000000000000000200 [0x3088c0240300400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000010000000000020000040000 [0xc400429004580480200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4001000000000000000000000010000000100000000000000 [0xc2004b4160020e00100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000020000000000000000000000000000 [0x310011c40100800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk01
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk01 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x800210000000000000000010000000000040000000001400000000 [0xd7004c91f0023104e008240880201000] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x200004000000000000000000020000000000000000400100000000 [0xd51c4023082e0800300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x1000000000000000000000000000000000002000000000000000 [0x330010f40100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x10000020000000000210000000000000010000000000000000 [0x310ad008810047c1000200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10000000001400000000000000000040000000000000000000 [0x2709a008c41380200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000008000000000000000000000000000040000 [0x3100121c010480100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x10000000000000000040008000000000010000000000800000 [0xc41f8021bc4005c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000020000000000000000000000000000000000000000000 [0xc42b40200400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000040000000000000400000000 [0x32401168010880100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000000000000 [0x3240100400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000001000020010020000000008000000000400000000 [0x1f0013249c12c03224710880300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x1004000000010000000000000000040000000000000000000200 [0x30801330a00085a0240200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x1000000000010000000000000000000000000000000000000000 [0xcc2800200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x1000000000000000000000000000000000010000000000000000 [0x330011000100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x1000001000000000000000000008000000000000000000000200 [0x330012d0630240300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000010004000000800000000000000000000000400100800000 [0x2e0aa008d50800223c2e05c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000008000040000000000400000000000 [0xd50046f0045a0b80200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200004000000000000000000020000000000000000000100800200 [0x5c01354c21c4200240500800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x800000000000000400020040020000000000000000001000000000 [0x35c891f803268710900300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000008000000400000000200 [0xb80135c4b0240300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x201004010000000000028000000000010000000000000000000200 [0x33001224012e058008d5308870240401000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x201000000100000000000000000000010000000000000000000000 [0xcc004b0004d51600200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000008000000000400000000 [0x4b004d70880200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800000000000000000008000000000010050000000000000000000 [0xd7004871604e1300400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000008000000000000000000000020000000000 [0xd7004870a40200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000400000000000000000000000000000000002000 [0xd70049a0340200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x800010000000000000000000000000000040000000000000000000 [0xd7004c41380200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000000004000000000000000000000048000000400000002000 [0xd70044b0b8022a84e0340300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000001000000040000000000048000000000000000000 [0xd72707e00c4e12c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800004000000000000008000000000010010000000000000000000 [0x35c013080121c581300300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800200000000000400000040020000040000000000001000000000 [0x35c7e008c92687100c5a0900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800010000000000000020000020000000000000000000000000000 [0x35cc4008891c40200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800210000000000000000000000000000000000000001400000000 [0x3240135cc4008240880200c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000210000000000000000000000000000000 [0x39801204011f00100c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000010000000000000000000000000000000000000000000000000 [0x364013100100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000040020000000000000000000000000000 [0x7e004d91c40200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000020000040000000000001000000000 [0x1c4013645a0900300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000400000002000 [0xb801364400340300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000040000000000040000000001000000000 [0x7e0044e004d90900200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000001000000000000000000000000000000002000 [0xd9004900340200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000020050000000000000000000000000000000 [0xd9004890047e1f00200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000011000001000000000000000000000000000001000000000 [0x2d00127001364b80900300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000210000000000000000010020000000008000000000000000000 [0x36401310011f071008c912c0201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000010000000001000000050000000000000000000001000000000 [0x9c004c41f87c00cd90900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000010000000000400000040000000040000000000000000000000 [0x268013107e008d91680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000200000000000000000040000000000040000000000400000000 [0x324013647e0084e0880200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000010008000000000000000000100000000 [0x1f0013986f0800300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100800004000000000000000000020000000000000000000000800000 [0xd7004e03087105c0400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000200008000000000000000000000000000 [0xe6004811bc0200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x4000000000001000000000000000000000000000000000000100800000 [0x8001398b405c0300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x4000000000000020000000000200000000000000000000000100000000 [0xe6004ad004810800200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000020000000000040000000000000000000000000000000 [0xe6004ad1f80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000010000000000000000000000000000000100000000 [0x398a00800300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000020000000000040000000000000000000000100000000 [0xe60047e004ad0800200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000100000000008200008000000000010000000000800000 [0x398012c087008811bc4005c0400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000100000000000040008000000000000000000000000000 [0x1f801398b01bc0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000100010000000200000000000000000000000000000000 [0x398a0008b02040200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x4000000010001000000000000040000000000000000000000000800000 [0x39801310012d07e05c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000000004000000001000000000000000040000000000000000000200 [0x398013089c0085a0240200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000001000000000000050000000000000000000000000800000 [0x398011f0012d07e05c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000010000000000000000040000000000000000000000000800000 [0xe6004c40047e05c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000000004000000000000000000000000000000000000000000 [0xf22a80200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20002000000000000000001000000000000200000000000000000000000 [0x364013a4901740300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000004000000000001000200008000000000000000000000000000 [0xc2240023c8811bc0300800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk02
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk02 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x100000000800210000000000000020000000000000040000000000400000000 [0x35c013e0c9008c42244e0880400c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000001000000010000000000000000000001000000000 [0x9c0047c004f80900200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000000000008000000000000000000000000000002000 [0xf6004870340200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x20000000800004000000000000000000000000000000000000000000000000 [0xd7004f53080200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000200000000010000000000000000000000000000000000000000 [0xc9004f52800200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000010000000000000000000000000040000000000000000800000 [0xc40045a004f505c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x4020000000000000000000001000000000000200000000000000000000000 [0x3c8013a4901740300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000200000000000000000000000000000050012000000000000000000 [0x3d4d5168580104c1240200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000000000000000000000000000000000000100000000 [0xf60800200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x24000000000000000000000000000000000000000000000000000000000000 [0xf53c80200400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000000000000000000000010040000000000000000000 [0xf6004581380200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000000000000000040000000000000000000000 [0x3e0011680100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x40000000800000000000000000000000000000000000000000000000040000 [0xf6004d70480200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x40000000000000001000001000000040000000000000000000000000000000 [0xf6004b40049c1f80200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000000000000000000000000000000400000000 [0xf80880200400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000001000000000000000000040000000000000000000 [0xf8270021380100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000000010000000040040000000000400000000 [0xf80047c0045a0044e0880201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000001000000010000000000000000000000000000000 [0xf8270021f00100800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x100000000000200000000000400000000020000000040000000000000000000 [0x3e00126801324711380300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x100000000000000010100000000000000000000010000000000000000000000 [0x3e0b0008b81600200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000000000100000000800000000000000000000000000000000000 [0xb0004f823c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000001000000050000000000000000000000000000000 [0x3e09c0087e1f00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000100010000000000000000000000000000000000000000 [0xf8004b02800200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000010000000000000000010000000000000000000000000000000 [0xf8004c41f00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000004000000010000000000000000000000000000000000000000 [0xf8308022800100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000200000000000000000010000000040000000000000000000000 [0xf8004c91f0021680100c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x100000000800000000000000000000000020000000000000000000000000000 [0xd7004f81c40200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000000001000000000000000000000000000010000000100000000800200 [0xf83300216017008380240200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000210000000000400000040000000000000000000000000000000 [0x3e0013249a008c41f80200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000800000000000000000000000000000000000000000000400000000 [0xf8004d70880200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100000000800200000000010000000000000000000000000000000000000000 [0x3e0c9008d72800200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000800200000000000400000000000000040000000000000000000000 [0x3e0013249a008d71680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000800210000000000000000000000000000000000000000000000000 [0x3e0c9008d73100200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000000000010020000000040000000001000000000 [0x1000047c0044e004710900201000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000010000800000000000000000002000000000000000 [0xfe004a00048f0f40200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000000000000000010002000000000000000000 [0x58004fe1240200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000002000000000000001000020000000000000008000000000000000000 [0x364013e0890089c12c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000002000000000000000000000200000000000000010000020000000000 [0xf8004d9204400a40400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x120000000000000000000010000000000000000040000000000000000800000 [0x3e001168013d4a005c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000001000000000000000040000000020000000000000 [0x168013f89c0d40300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000008000000000000000000000000400000000 [0x87004fe0880200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000010000000000000000000000010000001000000000 [0xfe004a0100020900100c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x4000000000200004000000000000008000000000010000000000000000000000 [0xfe30802354871600300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000001000000000000000000000000000000000010000000000000000 [0xcc004fe1000200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000100000000000000000000000000000100000000000000 [0xb0004fe0e00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000200000000000000100000000008000010012000000000000000000 [0xfe004981bc02354580084c1240201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000000000000000000000000000000000000800000 [0x4000105c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4020000000000200000000000100000000008000040010000000000000000000 [0xf5004c9004981bc021684c008043d4013246f13003008003f801] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000000000000000000000008000000000000000000 [0x10012c0200400] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000010000000000000000000000000000001000000000 [0xa0005000900200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000000800000000000000000000000000000800000 [0x1000048f05c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000000020000000000000000000000001000000000 [0x89005000900200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000000000040000000000000000000001000000000 [0x7e005000900200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000000800000000000000000000000000000000000 [0x10023c0200400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000001000000000020000000008000000000400000000 [0x400012704b008710880200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000400020000000000000008000000000400000000 [0x268014004b008890880200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000001400000000000000000040000000000000000000 [0x1000049c268021380100c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x10000000000000200000000000000000000000000040040000000000000000000 [0x100004c90045a1380200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000000000010000000000100000000000040008000000000000002200 [0x16801400b812c032300d0240300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000010000000000000000000000002000000000000000 [0x100004a00f40200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000010000000000000000000000000000000000000000400000000 [0x100004c40880200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000001000010000010000020000000000000000000000000000000000 [0x330012e001400a02240300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000210000000000400000000000000000040000000000000000000 [0x400013249a008c41380200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000200000000000000000800000000000000008000000400100002000 [0xd50050023c0212c2e008200340201000] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk03
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk03 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x50000000000000000000000000400000000000000000000000000000000000000 [0x102005002680200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000000000000000010000000000000000000000400000000 [0x1021f0020880100800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x10000000100800000000000000000000000000000000000000000000000800000 [0x100004e0004d705c0200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x10000000000800004000000000000000000000000000000000000000000000000 [0xd7005003080200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000800000000000000400000000020000040048000000000000000000 [0x1000049a1c40235c5a0084e12c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000800000000000000000020000000000040000000000000000000000 [0x4000135c891680300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x10000000000800000000000000000000010000000040000000000001000000000 [0x4000135c7c0085a0900200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000800000000000000400000010000000000000000000000400000000 [0x400012687c008d70880200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000800010000000000000020000000000040000000000000000000000 [0x1003100235c891680300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000800004000004000000000000020000040000000000000000002000 [0x4000135caa16803308710340300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000002000000000000001400000000020000000040000000000000000000 [0x100364022709a008711380200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x10100000000000010000000000000000000020000000008000000000000000000 [0x310013e0710090012c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10004000000000200000000000000000000000000040000000000000000000000 [0x100004f2324021680100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000100800000000000000000000000000000040000000000000000000000 [0x100004e0004d71680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10004000000800000000000000000000000000000000000000000000000000000 [0xf20050035c0200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x14000000000000000000000000000800000000000000000012000001000000000 [0xfe0048f1003d00d000900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10100000000800200000000000000000040020000000048000000000400000000 [0x3e0c90090035c7e12c041c44e0880300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x14000000000000000000000000100000000000000000000000000000000000000 [0x100004fe2600200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x40000000002000000000000001000000040000000000000000000001000000000 [0x408012707e008d90900200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x40000000000000000001000000000000000000000000000000000000000000000 [0x408012d00100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000000000000020000020000040000000000000000000000 [0x10200471004891680200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000000000000000014000000000000000000000000000000 [0x4087c1e80300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000000000400000040000000000040000000000000000000 [0x40801268011f8011380101000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x40000000000800000000000000000000050000000000000000000000400000000 [0x1021f00235c7e0880300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x40000000000000210000000001400000010020000000000000000000000000000 [0x1023109c00cc92687c1c40400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x40000000002000000000000000000020000000000040040000000001000000000 [0x10200489138023645a0900300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x40100000000000000000000000000000000020000000008000000000000000000 [0x102004f81c40212c0100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x40000000002000010000000000400000000020000000008000000001000000000 [0x408c4008d92687100c4b0900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x40000000002000010000000000000000000000000000000000000000000000000 [0xd9005023100200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x40004000000000010000000000100000000000000000010000000000000000000 [0x408f2008c4260021300100c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x44000000000000010000000000000000000000000000010000020000000000000 [0x408013f8c40084c0d40200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x40100000002800200000000000000000050020000000000000000000000000000 [0x3e001408d9008d71f8023247c1c40301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x44024000000200200000000000000000000008000000002000020000000000000 [0x102004f5004f23246f00cfe354490d40401000] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x400000000000000000000000000000800000000000000040000000000000802000 [0x10623c1700c4e0340200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x200104000100000010000000000000000000000000000000000000000000000000 [0x3c801414e0008f83100200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200004000000000000000000000000000000000000000000000000000000800000 [0xf20050505c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x50000000000800200000000000000000000000000000040000000001000000000 [0x40801400d70084e004c90900201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x50000000000800000000000000000000010000000000008000000000000000000 [0x1021f002400d712c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000100000000000000000000000000000000040000000000000000800000 [0x16801414e005c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200020000000000200000000000000000000000000000000000000000000000000 [0x414013d4013240100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200004000100000000000000010000000000000000000000000000000000000000 [0xf200505380022800100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200020000100000010000000010000000000000000040000000000000000000000 [0xe000505310023d4a01680300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x400000000000000000000000000000000000000000000000002000000000000000 [0x1060f40200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x210000000000000010000000000000000000000000000000000000000000000000 [0x105005003100200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x210000000000000000000000000000000000000000000000000000000000000000 [0x414014000100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x210020000000800004000000010000000000000000040000000000000000000000 [0x41401400f53080335ca01680300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x400000000000000000000000000000020000000000000000002000000000000000 [0x106004890f40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x400000000000000000000000000000000000000000000000010000000000000000 [0x1061000200400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x400000000000000000000000000000800000000000000000000000000000000000 [0x10623c0200400] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x400000000000a00000000000000000000000000000000000000000400100800000 [0xd7004d5080024182e05c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x400000000000001000000000000000820000000000000000000000000000000000 [0xcc0050623c022240100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x400000000000000000010000000100000000000000000000010000000000000000 [0xb800498005061000200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x400000000000000000010000000000020000000000000000000000000000000000 [0x106004b82240200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x400000000000000000010000010100020000000000000000010000000000000000 [0x98004b822402418a01000300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x400000000000800000000000000000000000020000000000000000000000000000 [0x10635c021c40100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x400000000000200004010004000000000000020000040000000000000100000200 [0x418aa008c22e07100cd5168200240400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x400000000000800000000000000400100000020000000000000000000000000000 [0x418d70088c0049a1c40200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x410000000000000000010000000000800000000000000000000000000100000000 [0x41801400b823c030800100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x400100000000000000000000000000008000000000000000000000000000000000 [0x418f821c0300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x400000000000a00000000000000000000000000000040000000000400000002000 [0xd5005061682e00cd70340200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x404000000000000000010000000000000000000000000000000000000000000000 [0x106004fe2e00200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x440040000000000000001000000000000000000000000000000000001000000000 [0x408f6008b4005060900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x410000000000a00000000000000000800000000000040000000000400000000200 [0x10035c024188f0b8033545a0240300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000000000000000800000000008000000000000000000000000 [0x8f0050b18c0200800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk04
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk04 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x8000000000000000000000000000000000000000000000000000000000000000000000 [0x45c0100400] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x10000000000000800000010000000000800000000000000040000000000100000000 [0x4300135cb80088f138020800101000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x8400000004000000000000000000000000000000000000000000000000000000000 [0x1060050b3980200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x8004000000000000000000000010000000000000000000000000000000000000000 [0x42c013f8012800100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x8000100000000000000000000010000000000000000000000000000000000000000 [0x10b3e0022800100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000000020000000004000000011000000000000000040000000000000000000000 [0x10b004e93089c00ca01680200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x8000000004000000000000000010000000000000000000000000000000000000000 [0x10b004e62800200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8000100004000000000000100000000000000000000000000000000000400000000 [0x10b398023e0b00880300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x8400000000000000000000000000000800000000000000000000000000000000000 [0x10b0050623c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8040000004000000000000000000000000000000000040000000000000000000000 [0x102004e60050b1680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8400000000000000000000100000000008000000000000000000000000000000000 [0x42c01418b021c0300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000004000000000000000000000008000000000000800000 [0x10c2a80212c0105c0100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000000400000000000000000040000000000100002000 [0x268014304e008200340200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000000000808000000000000000000000000000000000 [0x8f0050c21c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000010000000000020000040000000000000000000000 [0x10c00471004a01680200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000000000200000000010000000000020000000000000000000000000000 [0x10c004c9004a01c40200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000010004000000800000000000040040000000000000000000 [0x10c004b823c022a85a1380300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000800000000004000000000000020000000008000000000000002000 [0x10c2a80235c4b008710340200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x10004000000000000000000100000000000000000000000000000000000000000000 [0xfe0050c2c00200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x10000120000000000210000000000000000000000000000000000000000000800000 [0x10c3d4023e0c4008c905c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10000004000100000000000000000000000000000000000000000000000000000000 [0xf20050c3800200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000004000000000000100010000000000000008000000000000000400000000 [0x10c004e62c0a000c630880200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000020000100000000000000000000000000000000000000000000000000000000 [0xf50050c3800200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10004000000000000000000000000000008000000008000000000000000000000000 [0x430fe0088718c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10004000000000000000000000000000008000000000000000000000000400000000 [0x21c01430fe0880300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10004000000000000000000000010000000000000008000000000000000000000000 [0x10c3f8022800118c0100c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x10010004000100000210000000000000000000000000000000000000000000000000 [0xf2004e032402431003100300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10010000000000000000000000000400000000000000000040000000400000000000 [0x4009a0090c138020b80100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10010000000000000000000000000000100000000000000008000000400000000000 [0x400014308c0084b0b80200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10010000000000800000000000000000800000020000000048000000000000000000 [0x35c014008f008710044e12c020108f00471004d712c0200c0043001] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10400000004000000000000000000000000000000000000000000000000000000000 [0x1060050c3980200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10044000000000000010000000000100000000000000000002000000000000000000 [0x10c4080231098008fe1240200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x18000100000000000000000000000000808000000000000000000000000400000000 [0x4300123c0142c87008f80880201000] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x8000000000000002000000000000000000020000000000000000000000000000000000 [0x45c01364012240100c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000010000000000000000040000000040000000000000000000000 [0x117004c41f8021680100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000000000000000000100000008000200000010000400000000000 [0x45c0123001100011bc5d0b80301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000000000000000000000010000000000040000000000000000000 [0x1171f0021380100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000000000000000000000000000000200000000000401000000000 [0x45c011742e0900300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000000000000000000020000000000000040000000000000000000 [0x117004891380200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000000000000001000000010000000040000000000000000000000 [0x9c005171f0021680100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000000000000000400000050000000040000000000000000000000 [0x2680145c7e1f0031680100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000000000000010000000000000000000000000000000000000000 [0x1172800200400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x8000000000000000800000000000001000000040000000000008000000000000000000 [0x45cd72707e12c0500400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x8000000000000000001000000000000000000000000000000000000000000000000000 [0x45c013300100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000200000000000400000050020000000008000000000000000000 [0xc92687c1c40445c7e12c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000000200200000000000000000000000000010000000020000000000000 [0x3240145c58008d50d40200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x8000000000000002000000000000000000000010000000000000000000001000000000 [0x45c7c008d90900200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000000800010000000000000000010000000000040000000000000000000 [0x11735c7c00cc41380200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000002000000000000000000000010000000000048000000001000000000 [0x364011f0011380145c4b0900301000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x8000000000020000000004000000000000000000000000000000000000000000000000 [0x45ce93080300400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x8000000000000002000200000000001400000000000000000040000000000400000000 [0x3640145cc92709a0104e0880200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x8000000000000002000004000004000000000000000000000000000000001000000000 [0x11730802364aa0900300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000002000000000000001000020000000000040008000000001000000000 [0xd90049c004891680245c4b0900301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000002000200000000000400000010020000000000000000000000000000 [0x3640145cc92687c1c40500800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x8000000000000002800200000000000000020040000000000040000000000000000000 [0x3640145cd71f803324891380300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000000002800000000000000000020000020000000008000000001400000000 [0x364012240145cd712c031c4240880301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000020000000000000000000000000000008000000000010000000000000000 [0x45ce90086f1000200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x8000000004000000000000000004000001000000008000000000010000000000000000 [0x117004f22a89000c6f1000200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x8000000000020002000000000004000000000000000000000000010000000000000000 [0x45c013a4aa008d91000200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000000000020000001000000000001000000000000000000000000000000000000000 [0x3300145ce92700300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8000000004000000000000000000000000000000000000000000000000000000000000 [0x1173c80200400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x8000000020000000000000000000001000000000000000010010000000000000000000 [0x1173d402270581300300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000000004000000200000000000000100000000000000010000000000000000000000 [0x3c8012600145cd51600300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8000000020000000200200000000001000000000000000010000000000000000000000 [0x3240145cf53549c1600500800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk05
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk05 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000100000000000000000000000000000000000400000000 [0x11b004b00880200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x10000000000020000001000000000000000000000000000000000000000000000000000 [0x118004e93300200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x8010000000000000000000000000000000000000000000000012000000000000000000 [0x45d0c0084c1240200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x8000050000000000000000000000001000020000020000000000000000000000000000 [0x45c01400014089c008891c40201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x8000040000000002000200000000000000000040000000000000000000000400000000 [0x1023640245cc90087e0880200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000010000000000000200000000000000000000000000000040000000000000000000 [0x11700500004c91380200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x8000010000000000000000000000001400000000000000000000000000001000000000 [0x117270024009a0900300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8000040100000000000200000000000400020000000000000000000000000000000000 [0x10200517268023e0c92240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x8008000000004000001000000000000000000000000000000000000000000000000000 [0x45c0142ce63300300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8000050000000000000010000000000000000040000000000000000000001000000000 [0x45c01408013107e009000900201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x8008040000000000001000000000000000000000000000000000000000000000000000 [0x1170050b005023300200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000210000000000000000000000000000000000020000000000000 [0xc900518310020d40100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000000000000100000000000000040002000000000000000000 [0x2605a009181240200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x8010040000000000000000000000001000000000008000000010000000000000000000 [0x1170050c4089c00c6f1300200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000000000000010000000000000000000000000000000000000000000000 [0x1182e00200400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000004000000000000000000000000000000000040000000000000000000000 [0xe6005181680200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000000002000000000000000000000000000000000000000000001000000200 [0x46024008d90240200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000000020000000000000000001000000004000000000000000000000000000000 [0x118004e9270021e80100c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x10008000000000000000000000000000000000010000000000000000000000000000000 [0x4600142c011f00100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x10000000024000000000000000000000100000000000000010002000000000000000000 [0x3c801260013d458009181240201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10000000004000000000000000000000000000000008000010000000020400000000000 [0x460013c86f00858004350b80201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000004000000000000000000000000000000000000000002000000000000000000 [0xf2005181240200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000000004000000000004000000000000000000008000000000000000000000002200 [0x118004f21bc023080d0240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x10000000100000000000000000000000001000000008000000000000000020000000200 [0x3e06f00918240290240400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x10000000100000000000000000000000000008000000000010000000000000000000000 [0x118004f8004871600200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x10000040000024000000004000000010000000004000000000008000000000000000200 [0x102005183a402398a0008c21e84b0240401000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x18010000020000000200000000000001000000000000000050000000000400000000000 [0x4300145cf53549c160054605a0b80300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x18000000000000002000000000000000000000000000000000000000000421000000000 [0x118005170a4023642e0900300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x18000000000000000000000000000000000000000000000000000000000000000000000 [0x4600145c0100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x18008000000004000000000000000010000000010000000000000000000000000000000 [0x4600142c01398a0009171f00201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000001000040000000000000000000000000000000 [0x900051b1f80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000040000000000000000000000000000000 [0x11b1f80200400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000010000008000000000000000000000000000000000 [0x11b2800221c0100800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000000000000100000000000000000000000000100000000 [0x125230020800100800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x80000400000000000000000000000010000808000000000000000000000000400000000 [0x2800146c8f00887005060880201000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000000002000000001000010000000000000000000000000000001000000000 [0x2d0012800146cd90900300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000100000000808000000008000000000000000400000000 [0x8f004b021c0246c630880300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000100000000008000000000000000000000000400000000 [0x11b00487004b00880200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000010000010000000000000000000000000000000000000000 [0xb80051b2800200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000040000002000000000000001000000000000000000000000000000100000000 [0x3d8012700146cd90800300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000040000000000000000000000000000040000000000000000000000000002000 [0x46cf60087e0340200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000100000000000000000000000000000000000000000000000000000000000000 [0x11b3e00200400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x80008004100000000000000000000000000008000000000000000000000000000000000 [0x46c0142c013f8f821c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80008004000004000000000000000000000000000000000000000000000000000000000 [0x46cfe0090b3980200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80008000100000000000000000000010000000000000000000000000000000000000000 [0x42cf80091b2800200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80008004000004000000000000100000000800000000000000000000000000000000000 [0x42ce62c00346cfe23c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80010400000000000000000000000010000000000000008000000000000000400000000 [0x10c005062800246c630880300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80010004000000000000000000000000000800000000000000000000000000000000000 [0x4300146cfe23c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000000000000000000000000000000000000000000000000 [0x4940100400] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000800000000004000000000000000000000000000000400000000000 [0x35caa009250b80200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000010000000000800000020000040000000000000000000200 [0x4940123c012e0710085a0240201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000004000400000000000000000000000000000000000000 [0x125004aa2680200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000004000000000000000000040040000000000000000000 [0x494012a85a1380300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000010000000000000000020000000000000000400000000000 [0x2e071009250b80200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000200000000000000000000000000000040000000000400100000200 [0x4942e008d5168200240400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000004000004000000000000020000000008000000000000002000 [0xaa0052512c02308710340300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000200000000004000400000000000000000040000000000100000000 [0x49401268012a84e008d50800201000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x20000010010000000000000000010000000000100000000000000040000000000000000000 [0x125005002e0024308c1380300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000010000000000200000000000000000800000000000000000000000000100000000 [0x494014008f008d50800200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000800000010004000000000000000000000040000000400000000000 [0xd72e0022a84e009250b80200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000010000000000a00004010000000000100000000000040000000000000000000200 [0x4950035c03354c22e0032305a0240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000000040000000000040000000000000000000 [0x49c011f8011380100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000000040000000000000000000000000000000 [0x49c011f80100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000020000000000000000000000001000000000 [0x89005270900200800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk06
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk06 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x80000000040000000002000200000000000400000000000000000000000000000000000000 [0x1023640249cc92680300800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x80000000000020000000000200000000000000000000000000010010000000400000000000 [0x127004f5160023244c0b80300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x80000000000000000002000200000000000400020000000000000000000000001000000000 [0xd900489005273249a0900400c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000800010000000000000020010000000000000000000001000000000 [0x89004d73107c00d270900200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000200000000000000000000000000000000010000020000000000000 [0x49cd50084c0d40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000400000000020000040000000000000000000000 [0x26871009271680200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000400000000000000000000000000001400000000 [0x49c9a008240880200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000800000000000000000000040000000000008000000000000000000 [0x49c0135c7e12c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000002000000000000000000100000000000200000000000401000000000 [0x2300149cd91742e0900500800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000002000000000000000000000040020000000000000000001400000000 [0x127004d91f8021c4240880300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000002000000000000000000100000000000200000010000001000000000 [0x8c00440005273645d0900400c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000000020002000000000004000000100200000000000000000000000000000000 [0x3a40149cd92a88c2040500800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000004000000000000000000000000000000000040000000000000000000000 [0xe6005271680200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000002000200000000000400020000020000000040000000000000000000 [0x1273649a00cc9224711380400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000020000000000000000001000000000000000000000000000000000000000 [0x127004e92700200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000004000000000000000000000000000200008000000000010000000000000000 [0xf2005272046f1000400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000020002000004000000000000000000000000200000010000001000000200 [0x40005273645d090043a4c20240300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000004000000000000000004000000000000000000000000000000401000000000 [0xf22a80249c2e0900300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x80000000010100000000000000000000000000020010000000000000000000000000000000 [0x1003e08900d271f00200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000100000000000000000004000000100000000000200000000000420000000200 [0x3e0012a8011742e00927230290240401000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000100000000000000000000000000000040000000040000000000000000000000 [0xf80047e005271680200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000100000000000000000000000000000000000000040040000000000000000000 [0x49cf80085a1380200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000100000000000000000000000400000000000000000008000000000000000000 [0xf8005272680212c0100c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000100000000800000000000001400000000020000000000000000000000000000 [0xf8004d72700249c9a1c40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000100000000800000000000001000000000000000040000000000001400000000 [0x1270049c004d7168023e0240880301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000010000000000000000000000001000000000020000000008000000000000000000 [0x4000149c710089c12c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x80000000040000000000000000000000001000000000000000000008000000000000000000 [0x49d020089c12c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000040000000000000000000000000000000000000000000000000000000000000200 [0x102005270240200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000010100000000000000000000000400020000000000000000000000000000000000 [0x9a00527400f82240400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000040000000000000000000000000000000000020000000040000000000000000000 [0x49d02008711380200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000040000000000001000000000010000000000000000000000000000000000000000 [0x49c01408cc2800300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000040000000000000000000000001000000004000000040008000000000000000000 [0x1022700249c5a0087a12c0200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000040000000000800000000000000000020010000000040000000000000000000000 [0x49d021f00335c891680300800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x80008000004004000000000000000000000000000000000000000000000000400000000000 [0x45c013f8f2009270b80200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x80008000000000000000000004000000000000000014000000000000000000000000000000 [0x127005173087c1e80400800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x80000000050000000002000000000000001000020000000000040008000000001000000000 [0xd9005022700249c89168034004b0900301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000040100000000000000000000000000000000000000000040000000001000000000 [0x408011380149cf80900300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000040000000002800010000000000000020000000000040048000000000000000000 [0x12736402408c4008d72245a00c4e12c0201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000040100000000800200000000000400000000000000000000000000001400000000 [0x4080135c0149cc9268033e0240880301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000010044020000000200000000000001000000000000000040002000000000000000000 [0x1270050c4089c00cf5168023f8d51240301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000008000000000000000000000000000000000004000000040000000000000000000200 [0x7a0052742c5a0240400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80008000000000000000000000000000000000000000000000000000000000400000000000 [0x117005270b80200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x80008000000004000000000004000004000000100000000000000000000000001000000000 [0x45cf2008c22300249caa0900300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80008000000000000000800000000000000400000050020000000000000000000400000000 [0x1272680245cd71f87c010710880200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80008000000000000000001004000000000000000004000000040008000000000000000000 [0x3300149c5a009173087a12c0400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80008000000004000000000000000000000000100000000000000000000000000000002200 [0x127005173c8022300d0240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80008000000100000000000200000000001000000040000000000000000000000000000000 [0x49cf83240345c9c1f80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80008000000100000000000000000000000000000000000000000000000000021000000200 [0x45c24009273e0290240400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80008000000100000002000000000000000000000000000000000000000000001000000000 [0x1173e00249cd90900300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x80008000040004000000000000000000000100000000000000040000000020000000000000 [0x117005023c80249c5a008980d40201000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x80008000040000000000000000000000000000000000000000040008000000000000000200 [0x45c014080149c5a0084b0240201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80008000010000000000000010000000000000000040000000000000000000000000000000 [0x49c0145c01400c41f80300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80008000010000000000000000000000000000020010020000000000000000000400000000 [0x49d00009171f002224710880300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80008000010000000002800000000000001000000040000000000008000000000000000000 [0x49d003640345cd72707e12c0500800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80008000040000000002000010000000000000000010000000000000000000000000000000 [0x1170052736402408c41f00300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80008000040000000000000000000000001000000010000000040008000000000000000000 [0x4087c009271680245c9c12c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80008000040000004000000004000000000000000010000000000000000000000000000000 [0x102005273980245cc21f00300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x80010000000000000000000000000000000000000000000000000012000000000000000000 [0x49d180084c1240200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80008000050000000000000000000000000000020040000000040008000000000000000000 [0x45c014080149c89168034007e12c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80008000040100000000800000000000001400000010000000000000000000001000000000 [0x127005023e09c00cd71f00245c9a0900301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80008008040000004000001000000000001000000010000000000000000000000000000200 [0x10b00502330023989c009271f00900c04408cc0092742ce6024040080045c01] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80010000000000020000000000000000000000100000000000000000000000000000000200 [0x1183a40249c8c0240300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80010000000000000000000004000000000000100000008000000000000000420000002000 [0x1183080249c6f0b803230290340300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80010000004000000000000000000000000000000000008000000002000000400000000000 [0xfe0046f00527460490b80400c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk07
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk07 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2000000000000000000000001000000000000000000014000000040000000000000000000200 [0x12d330021f07a0085a0240200c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x100000000200004000000000210000000000000000000020000000000000000000000000000 [0x1283c802414c4008c91c40200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000800014000000000000000000000000040000000000000000000000 [0x4a001310c2008d71680200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000001004000000000000000000000000000000000000000000000000 [0x4a0cc3080300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000000000011000000000000000000008000000000000000000 [0x4a0a00089c12c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000000000000000000010000000000000000000000000000000 [0x1281f00200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000000000000000000000020000040000000000000000000000 [0x4a0011c4011680100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000004000000000000000000000000000000000000000000000000 [0x1283080200400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000800010000000000000008000000000000000000000000000000000 [0x128004d73100221c0100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000800000000000000000000000000000000000000000000000042000 [0x48014a0d70340300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000800014000000000000000000000000000000000000000000000000 [0x4a0d7008c43080200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x100000000000040000000000004000000000000000000000000000040000000020000002000 [0x1283d8c200c4e004290340200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000040000000000000000000000000000000000000000000000000000000040000 [0x4a0f60480300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000024000000000000000000000000000000000000000000000000000000800000 [0x3c8014a0f505c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000040000000000000000000000000000000000000010010000000020000000000 [0x3d8014a04c008580a40200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100000000010024000100800200000000000000000000000000000000000000000000800000 [0xf53c8024a10035c03380c905c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000120000000000000000000000000000000000000040000000000000000800000 [0x3e001168014a0f505c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000200004000000000000000000010000000000020000000000000000000000000000 [0x4a001414f2008a01c40200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x100010008000000000000000000000000000000000000000000040000000000000000000200 [0x1284600242c5a0240300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x100008000000000004000000000000000010000000004000000000008000000000000000000 [0x128004e62800245c7a12c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000010000000000000800010000000000000000000000000000000000000000000000000 [0x1280050c004d73100200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000010000000000000800000000000010000000000020000000000000000000000000000 [0x430014a0d7008a01c40200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000010010000000000000000000000000000000000000000000000000000000000000000 [0x1280050c4000200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100010000000000000000001000000000010000000004000000000000000000000000000200 [0x11800528330a000c7a0240200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100008008000000000000000000000000000000000010000000040000000000000000000000 [0x4a00145c7c0090b1680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100010000040000020000000000000000001000000010000000000000000000000000000000 [0x118004e9270024a1021f00300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000008000000000000000000000000 [0x12d18c0200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x180010008000000004000001004000000000000000000000000000000000000000000000000 [0x4600149d0b398034a0cc3080300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x180000008000000000000001000000000000000000000000000000000000000000000000000 [0x4a00149d0b3300300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000000000000000000000000 [0x4b40100400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000800000000000000000000000000000000000 [0x12d23c0200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000008000000000000000401000000200 [0x1bc014b42e090030240100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000100000000000000000000002000000000000000 [0x4b4980f40300400] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000400000000000000000000000000000800000000008000000000000000000000000 [0x4188f0092d18c0200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000104000002000000000000000001000200008000000000010000400000000200 [0xf83c802240400086f0b8023648102403010f80046f10002364810240300c004b401] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000100000000000000000100000000000000000000000000000000000000000000 [0x12d004f82c00200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000100000000000000000000000001000000008000000000000000420000000200 [0x12d004f80046f0b802240290240301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000020000000004000000000000000010000000000008000000000000000000 [0x12d1f0023a4c212c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000100000000000000000000000001000200000000000000000000000000000000 [0x4b490008f82040200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000100004000000000000000010000008000000000000000000000000400000000 [0xe6280024b487008f80880200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000100000000000000000100000000800000000000000000000000000000000000 [0x4b4b0008f823c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000100020000000000000000000000000200008000200000010000000000000200 [0x4b4013e0011bc5d100033a4810240301000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000004000000000000000000100000000000000000008000000000000000400000000 [0x3f8014b4b0008630880200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000004000000000000000000000000100000000000000000000000000000000000000 [0x4b4fe2600300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000004000000000000000000000000000000000000000000000010000000000000000 [0x12d004fe1000200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000004000000000000000000000010000000000000000000000010000000000000000 [0x4b4fe008a01000200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000004000000000001000010000010000000000000000000000002000000000000000 [0xcc004fe2e0024b4a00f40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000004000000000000000010000000000000000000000000000000000000000000000 [0x12d004fe2e00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000040000000000000000000000000000000014000000000008000000000000000200 [0x12d005021f0021e84b0240300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000008000000000020000000000000000000000000000000000000000000000000000000000 [0x12d005173a40200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000010000100000000000000000100000000000000000000000000000000000000000000 [0x4b50c008f82c00200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000410000000000000000000000000000000000000000000000002000000000000000 [0x400014b5060f40300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000404000000000000000000000010000800000000000000000000000000000000000 [0xa00052d418fe23c0400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000414000000000000000000000000000800000000000000000000000001000000000 [0x3f88f0092d419000900400800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000008000000000000000000004000000000000000000000000000000000000000000000000 [0x12d005173080200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000010004000000000000000000000010000000000000008000000000000000400000000 [0x10c3f8024b4a0008630880200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000008000000000000000000004000000001000000004000000000000000000000000000000 [0x12d2700245cc21e80300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000010000000000000000001000000000011000000010000000000008000000000000000000 [0x118004a00052d3307c00c9c12c0201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000010000000000000000000000000000000001000000000000000000000000000000002200 [0x4b401460012400d0240300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000010000000000000000000000000000000000000000000000000000000000400000000000 [0x12d005180b80200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000010000000000000000000000000100000000008000000000000000000100000000000200 [0x1180052d2c00221c380240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000080000400100000000000000000000000000808000000000000000000000000400000000 [0x46c8f0092d21c02418f80880300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000010000000000000000001004000000000000000000000000000000000000000000000200 [0x12d33002460c20240300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000080008400100000000000000000000000000800000000000000000000000000000000000 [0x11b0052d42c02418f823c0300c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk08
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk08 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x20080000000040020000000200000000000000000000000000000040010000000400000000000 [0x4c40149d02008f5354021684c0b80301000] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x20000000000200120000000000004000000000000000000000000000000000000000000000000 [0x4c401414013e0f53080300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000000000010000000000000000000000000000000000000000 [0x1312800200400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2100000000000000000000001000000000010000000000000000000000000000000000000000 [0x4b4014a0cc2800300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2080008000000000004000000004000000000000000010000000000000000000000000000000 [0x12d005273980245cc21f00300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2080000008000000000000001004000000000000000010000000000000000000000000000200 [0x4b40149d0b330033087c0240300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x2000080018000000000000000000000100000000008000000000000000000000000000000000 [0x46d0c0092d42cb021c0400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2080008000000004000000000004000000000000000200000000000000000000400000000000 [0x49c0145c013c881008c20b8020112700517004c22040200c004b401] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2100008008000000020000000000000000000000000010000000000000000000000000000000 [0x4b4014a00142ce9009171f00201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2100000000000000020000001000000000000000000010000000040000000000000000000200 [0x12d004e9005283307c00c5a0240201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000000000000001000040000000000000000000000000000000 [0x131240021f80100800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x20000000000040000000000000200000000000000000000000000000000000000000000000000 [0x102005313240200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000020000100000000000000000000000000000000000000000000000000000000 [0xf5005313800200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000014000000000000000000000000000000000000000000800000 [0x131004c4004c205c0200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000040000000000000000000000010000000000000000000000000000000100000000 [0x4c401408a00800300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000040040000000000000000000000000000000000000000000000000000000000000 [0x4c5023d80300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000040020000000000000000000000000000000000000010002000000000000000000 [0x4c4013d458009021240200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000200100000000800000000000000000000000000000000000000000000000000000 [0x4c4f80090535c0200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x20000008000000004000000000200000000000000000000000000000000000020000000000000 [0x4c40145cf2324030d40100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x20000000010000000000000000000000000000000000000000000000000000000000000000000 [0x1314300200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000400000000000000000000000000000000000000000000000000000000000000000 [0x4c4014180100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000200120000100000200000000000000000000000000040000000000000000000000 [0x3d4014c4f832403414e01680300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000440040000002000000010000000000000000000000000000000000000000000000 [0x131005063d802408d92e00300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000010010000000000800010000000000000000000000000040000000000000000000000 [0x1310050c400c400cd71680200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000010010000000000000004000000000000000000000000000000000000000000800000 [0x4c40143100008c205c0200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000010040000000000000000000000000000000000000000010000000000400000000000 [0x43001160014c5020b80300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x20000010010000000000000000010000000000100000000000000040000000000000000000000 [0x1310050c31002460981680300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000008010000000000000200000000000000000000000000000040002000000000000000000 [0x131430021680145cd51240300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000008000040000000000000010000000000000000000008000000002000000000000000000 [0x4c4013100145c6f009021240201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000010010000000000000000000000000000000000000000000000000000000000000000000 [0x131005184300200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000010010000020000000000200000000000000000000000000010010000000000000000000 [0x1180050c3d4024c4c9008581300201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000010010000004000000000000000000000000000000008000000000000000000000000000 [0x11800531430f21bc0400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000080000440000000002000000000000000000000040000000000000000000000000000000 [0x106005314080246cd91f80300c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x200000000000010000000000000000000000000000800000000000000000002000000000000000 [0x400014d48f0f40300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000000000000000010040000000000000040000 [0x1351604e0480400400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000 [0x4d40100400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20080008000040000000000000010000000000100000000000000000000000020000000000000 [0x49c0145c01408c4008980d40201117004c4005270d40200c004c401] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20080000010000000000000000010000000000100000000000000010000000000000000000000 [0x4c40149d0c008c4260021600101000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20100000010000100000000000000000000000000000000000000000000000000000000800000 [0x430014c4f80092805c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000000000000000000010000000000000000000 [0x4d4011300100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000000000000000000000000000000000002000 [0x1350340200400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000000000000000000040000000000000000000 [0x1351380200400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000004000000000000000000000000000000000000000000000000 [0x4d4013080100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000001000000000000000000000000000000000000000 [0x1352700200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000100000000000000000000010000000000000000 [0x135260021000100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000010004000400800000000000000000000000000000000000 [0xaa005352e09a23c0400800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000200004000000000000000000000000000040000000000000002000 [0xd5308024d44e0340300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000200000000000000000100000000000040040000000400000800000 [0x354012305a138034d42e05c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000004000000000000000000000000000000000000000000000000000000000000000 [0x1353f80200400] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x200000000000400000000000000000000000000000000000000000040000000000000000000200 [0x4d5060085a0240200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000010000000000000000010000000000000000000000000000000000000000002000 [0x4d401400b80340300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000010000000000000000000000000100020000000000000000002000000000000000 [0x400014d498008890f40200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000010000000000000000000000000100020000000000000000000000000000000000 [0x4d498009002240200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000010000000000000000000000010000820000000000000000010000000000000000 [0x135005002808900c8f1000200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000400000000000000000000000000000000000000000000000000000000000000000 [0x1354180200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000010000000000000004010000000000000000020000000000000000400000000000 [0x100005352e07100cc20b80200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000400000000000000000000000000000000000000000000000000000001000000000 [0x135005060900200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000400000000000000000000000000000020000000000000000000000001000000000 [0x13500489005060900200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000400000000000000000000000000000000040000000000000000000001000002000 [0x4d4014187e008240340200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000400000000000000000000000000000000040000000000000000000000100000000 [0x135005061f8020800100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000400000000000000000000000000000020000000000000000000000000000000000 [0x135418022240100800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000400000000000000000000004000400000000000000000008000000000100000000 [0x4d4012a89a0090612c020800101000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000400000000000000000000000010000000000000000000000000000000000000000 [0x4d5062800300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000400000000000000000010000000000000000000000000000000000000000000000 [0x106005352e00200800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk09
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk09 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000010001100010000000000000000000000000000000000000000 [0x4e401310b4008b02800200c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000000000000000000000000000000100000000 [0x4e4a00800300400] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x200020000010400000000000000000000004000000000000000000000000000000000000802200 [0x10c2a8024d50605c034940d0240300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200020000000010000000000000000010000000400100000000000000000000000000000002000 [0x4d40149500008b82688c0340400c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000080000400000000000000000000000001001000000000000000000000000000000000000 [0x46c01418014d49c2400300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000010400000000000000000010000000400100000000000000000000000000000802000 [0x10c005354181700cb82688c0340400c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x200000000000404000000000000000000000000000000000000000000000002000000000000000 [0x3f8014d5060f40300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200020000000000000000000000000000000000000100000000000000040000000400100000200 [0x1350048c138024942e008200240201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200020000000400000000000800000000004000000100000000000000000000000000000000000 [0x4d50635c03494aa2300300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200020000000010000000000200000000000000400100000000000000008000000000000800200 [0x100004d5005352681700d252304b0240401000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200020000010010000000000000000000000000000800000020000000000000000000000000000 [0x4d401430014008f009251c40201000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000000000010000000000000000 [0x1391000200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x220000000000000000000000000000001000000000000000000000000000000000000000002000 [0x4d531008b40340200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x202000000000014000000000000000010000000000020000000000000000000000000000000000 [0x1350052d3f802400b82240300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x4e40100400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000001000000000000000000000000000000000000000 [0x1392700200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000000000010000000100800000 [0x4e4200084005c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000001000000000000000000000000000001100000000 [0x9c00424005390800200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000120000000000040008000000000000000000100000000 [0x2c0ad1f8034e46f0800300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000020000000000000000000000000000000000000000000 [0x1392b40200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000000010000000000000000000000000000000 [0x139280021f00100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000000000008000000000000000000000000000 [0xa0005391bc0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000004000000000200000000000000010000000000000000 [0x2a8014e4811000300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000020000000000050008000000000000000000100000000 [0xad0047e1f0024e46f0800300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000020000000000040000000000000000000000100800000 [0x1392b42000c7e05c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000020000000008000000000000000000000000000000000 [0xad0053921c0200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000010000000100800000000000000000000000000000000000 [0x4e498008b823c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000001020010000000240000000000000000000000100000000 [0x4e4a0008ad1f8022d0810800300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000120000000008000008000000000010000000000000000 [0x4e4ad008b021c6f1000400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000010000000000000000000000000000000000000000000000 [0x4e4012e00100800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000010000020000000008200008000000000010000000000000000 [0x310ad00887005392046f1000400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000010000000000000000040000000000000010000000100000000 [0x4e4011f840008c40800200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000010000120000000000210000000000000000000000000000000 [0xc42b4024e481008b01f00200c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000000004000000000001000000000000100000000000000000000000000000000000000 [0x4e4013f8cc2600300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000004000000010000100000000008000008000000000000000000100800000 [0x310012c0014e487080033986f05c0301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000001004000000001000000000000000000008000000000000000000 [0xcc005393089c12c0400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000001000000000000100000000000000000000000000000000000000 [0x139004cc2600200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000001000000000000000000000000000000000010000000000000000 [0xcc005391000200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000001000000000011000000010000000000000000000000000000000 [0x280014e49c008cc1f00200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000004000000000000000000000000010000000000000010000000000000000 [0x139004e60047c1000200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000004000000000000000000000000000008000000000010000000100800000 [0x139004e6080021bc4005c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000004000000000000000010000000010000000000000000000000000000000 [0x139004e6280021f00100c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000004020000000000000000000001000000008000200000000000020000002000 [0x1393c8023a46f17403240290340300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000020000000000000000000001000000000000200000000000000000000000 [0x4e4013a4901740300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000020000000000000000000000000014000000000000000000000000000000 [0x139004e90047c1e80200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000004000000000010000000000100000000000000010000000000000000000000 [0x3c80131098009391600200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000104020000000000000004000000000200000000000000000000020000000000 [0x4e4f8008f22a8023a4810a40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000020000000000000000000001100000000008000000000000000000000000000 [0xf5270024e4981bc0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000004000000000000000000000000000000000000000000000002000000000000000 [0x1393f8020f40100800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000400000000000000000000000000000000000000000000000000000000000000000 [0x1394180200400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000014000000000000000000000000000000000000000000000012000000000000000 [0x139400fe00c400f40200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000010000000000000000000000000000820000000000000000000000001000000000 [0x23c014e489009000900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000004000000000001000000000010000020000000000000000002000000000000000 [0x139004fe33002280890f40300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000010000000000000000000000000100800000000000000000000000000000000000 [0x260014e50023c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000040000000000000000000000010000000000000000000000000000000100002000 [0x139408a000c200340200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000040000000000000000000000000001000040000000000000000000000100002000 [0x139408021f801240200340300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000040000020000000000000000000000000000000000000000000000000000000000 [0x139408023a40100800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000010004004000000000210000000000000000000008000000000000000400000000000 [0x1393c802430fe310033246f0b80300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000410000000000000000000000000000020000000000000000000000000000000000 [0x418014e5002240300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000400000000000000000000000010000000000000000000000000000000000000000 [0x4e5062800300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000008000000000000000004000000000000000000000000000000000000000000000000 [0x10b005393080200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000010044000000000200000000000000000000000000000040000000020000000000000 [0x4e50c40803168013f8d50d40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000010040000000000000000000000000000000000008000000000000000000000000000 [0x408014e50c1bc0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000010044004000000000000000000000000000000008000000002000000000000000000 [0x40801430f21bc034e4fe1240300c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk10
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk10 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2002080010000040000004000000000000000010000000000000000000000000000000000000000 [0x13949d18408044b4e62800300800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2000080018000000000000000000010000000000000000000000000000000000020000000000000 [0x13945c02460c4009270d40200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000080000000000000000000000000000010001000000000000000000000000000000000000 [0x1390051b004a02400200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000018000000000000000000000000000000001100000000000000000000000001000002000 [0x13945c02460900088c004240340201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000010000000100000000000000000004000001000000000000000000000000400000000000 [0x1393e0022a801460900b80300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000010000000000020000000000000000000000000000008000000000000000401000000000 [0x139004e91bc024602e0900300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x2000000010000000000000000200210000000000000000000008000000002000000400000000000 [0x4e401354c4008c91bc02460490b80301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000010008000000000000000000000000011000000000000000000008000000000000000000 [0x4600142c01280014e49c12c0301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000018000000000000000000000000000001000000000000000000002000020000000000000 [0x1180053945c9c00c490d40200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000018000000000000000000000000000001000000000000000000000000000000000000000 [0x460014e5172700300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000018008000000020000000000000000010000000004000000040000000000000000000000 [0x4600145ce90093942c7a00ca01680201000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000080000000000100000000000000000000000000100000008000000000010000001000000200 [0x1391bc4000cf80900249c8c0240300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000080000000000004000000000000000000000000000000000000000000000000000000000000 [0x127005393c80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000080000000000000004000000000000000010000000000000000040000000000000000000000 [0x4e40149ce6008a01680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000080000000000020000000000000000000000000000000000000040010000000400000000000 [0x13949c023d4011684c0b80300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000080010000000000020000000000000000010000000010000000000000000000000000000000 [0x1183a4024e4a0009271f00200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000080010000000000000000000000000000000100000000000000000010000020000000000000 [0x127005394609800c4c0d40200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000080010000000000020002000004000000000000000000008000000000010000000000002000 [0x139005183a40249cd91bc03308400340301000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000010000020000000000000000000000000000000000 [0x4b4014e4a02240300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000000000000000000000000010000001000000000 [0x4e4400092d0900200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000080018008000000000000001000000000000000000004000000000000000000000000000000 [0x1180051700527330024e50b1e80301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000080018000040000000000000000000000001000000000000000040000000000000000000000 [0x45c014e5022700349d181680300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000180000000000000020000000000000000000000000000000000000008000000000000000000 [0x4a0014e527008e912c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000001100000008000000000010000400000000000 [0x1390052d23002240400086f0b80201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000000100000008000200000000000000000002000 [0x4e4014b4011bc5d0088c0340201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000010000000000000000000000010000001000000000 [0x1392804000d2d0900200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000001000000000010000000000000000000000000000000000000000 [0x4e4014b4cc2800300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000004000000001000000004000000000000000000000000000000 [0x12d270024e4c21e80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000004000000000001100000000000200000000000000000000000 [0x139004c2240024b48c1740300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000004000000010000000010000000040008000000000000000000 [0x4b47c008a0168024e4c212c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000008000000024000000000000000000000000000000000000000000000000000000000 [0x4e4014b40142ce93980300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000010000000000000000010000000000000000000000000000012000000000000000 [0x4e4014b401400b8008400f40201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000010000000000000000000000000000000000000000000000000000000000000000000000 [0x12d005394600200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000004000000000000000000020000040000000000000000000000 [0x13a004c21c4021680100c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2200000000000000000000000000000010000001001000000000000000000000000001000002000 [0x4e4014d49c240032e0240340300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2020000000000000000000002000000000000001000000000000000000000000000000000002000 [0x4e4014c49c008d90340200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2002100010000000000000000000000000000001000000000000000000008000000000000000000 [0x12d00528460024e49c12c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002100000000000000000000000000000000000000000000000000000008000000000000000000 [0x4b4014e52812c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2020000000000000000000000000200000000000100000000000000000000000000400000000000 [0x139260024c4c90b80300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2020000080000040040000000000000000000000000000000000000000000000000000100000000 [0x4e4014c40146c01408f60800301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2020000000000040020000000000000000000000000000000000000010010000020000000000000 [0x13900531408023d4580084c0d40201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2200000000000000000000000000000010000001000000000000000000000000000000000000000 [0x2e0014e5352700300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2202000000000000000000000000000000000000000000000000000000000000000000000000000 [0x1394d4024b40100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2200000000000004000000000000000010000000100800000000000000000010000000000000000 [0x2e0014d498009393f88f1000400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2200000000000000000000000001000000000010100000000000000000000000000000000000000 [0x1394d402330a02600300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2200000000000010000000000000000010000000000000000000000000000000000001000000000 [0x1394d402400b80900300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000000000004000000000000000000000000000000001000002000 [0x4e8012a8240340300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2220000000000000000000002000000001000010000000040000000000000000000000100000000 [0x4e4014d531008b41f802364a00800301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000004000000000000000000000000000000000000000000000000 [0x4e8013080100800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x4000000000000000104000000000004000000000000000000000000000000000000000000000000 [0x4e8f2008f83080200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x4000000000000000020000000000000000000000000000000000000040000000000000000000000 [0x13a004f51680200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000200000000010000000000000000000000000000000000000000 [0x13a324022800100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000004000004000000000000000000000000000000000000000200 [0x13a004aa004c20240200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000004000000800000000000000000000000000000000000000000000000000000 [0xf20053a35c0200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000000100000000000004000000000000000000000000000000000000000000000000 [0x13a004f83080200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000100000000000000000000000000000000000000000000000000420000000000 [0x13a0042e004f80a40200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000100000100000004000000000000000000000000000000000000000000000000 [0x13a004f8004e03080200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x4000000000000200000000100000200000000000000000000000000000000000000000000000000 [0x13a00505004e03240200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000010004000000800000000000000000000000000000000000000000000000000000 [0x3c8014e90035c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000010000000000000004000000000000000000000000000000000000000000000000 [0x13a005003080200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000040000000000000004000000000000000000000000000008000000000000000000 [0x13a00502004c212c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000210104000100000000000000000000000000000000000000000000000000000000 [0x13a005003e0f200d053800200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000200024000000000000000000000000000000000000000000000000000000000000 [0x13a00505004f53c80200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000008000000020000000000000000000000000000000000040000000000000000000200 [0x13a3a40242c5a0240300800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk11
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk11 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x4020100000000000120000000000000000000000000000000020000000000000000000000800000 [0x13a00528005313e0023d47105c0301000] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x4000100000000000100000000800200000000010000000000000000040000000000000000000000 [0x13a00528004f83240235ca01680301000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x4000080000000000000020002000000000004000000000000000000000000010000400000000000 [0x3a4aa0093a1000249cd90b80300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x4000000010000000000000000000000000000001000000000000000040000000000000000000200 [0x4e801270014605a0240300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000000008000000004000000000000000000000001000000000000000000000000420000002200 [0x4e80145cf20082e004900a40d0240401000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000008000000000024000000000000000000000000014000000000008000000000000000000 [0x3a4e60093a1f00245c7a12c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x4000000008000000000000000000000000000000000000000000000000000000000000000000000 [0x4e80145c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000010000000000000000000000000000000001000000000000000000000000020000000200 [0x13a00518240290240400800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000010008000000020000000000000000000000000000000000000008000000000000000000 [0x1180053a42ce912c0400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000010000000100020000000000000000000001000000000000000000000000000000000000 [0x4e8013e001460e92400300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000080000000000000020000000004000000001000000000000000000008000000000000000000 [0x4e927008e93089c12c0400800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x4000100000000000000000000000004000000010000000000000000040000000000000000000000 [0x4e8014a0c2008a01680200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000080000008000000004000000000000000000000000000000000040000000000000000000200 [0x4e8e60092742c5a0240400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000080000000000100020000000004000000000000100000008000200000000000400000002000 [0x3e0014e8e9009271bc5d0b8043088c0340301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000080000008040000020000000000000000000000000010000000040000000000000000000000 [0x4e8e9009021f00249d0b1680300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000100000000000000000000800000000000000000000000020000000000000000000000000000 [0x4a0d70093a1c40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000100000000000000000000000010000000000000000000000000000000000000000000000000 [0x1280053a3100200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000100000000000000004000000000000000001000000000000000000000000000000000000000 [0x13a00528004e62700200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x4002000010000000000000000000000000000000000000010000000040000000000000000000000 [0x4e8014b47c009181680200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x4002000000000000000000000000000000000000000000004000000000000000000000000000000 [0x4e8014b4011e80100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000100008000000000000000000000000000000000000010000000000008000000000000000000 [0x4e8014a07c0091712c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000100000008000000000000000000000000010000000000000000040000000000000000000000 [0x4a0014e90b008a01680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000100008008000000000000000000000000001000000004000000000008000000000000000200 [0x4e8014a00145c9c0090b1e84b0240401000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4002000008008040000000000000000000000010000000004000000000000000000000000000000 [0x13a005170052d42c02408a01e80301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4002000000000000000000000000000000000000000100000000000200000000000020000000000 [0x12d174024e88c0a40300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4002000010000000000000000000000000000000000000000000000040000000000000000000000 [0x13a0052d005181680200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x4020000000000200000000000800014000000000000000000020000000000000000000000000000 [0x13a005310050535cc400cc21c40201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4002000010000000000000000000000000000010000000000000000000008000000000000000000 [0x4e8014b4a00091812c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4002000010000000000000000000000000000000001000200000000000000000000021000002000 [0x4b401460900093a2042900c240340201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4020000000000000020000000800000000000000000000000000000040000000000000000000000 [0x13a00531004f5004d71680201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4020000000000210000000000000000000000000000000000020000000000000000000000800000 [0x4c40141401400014e87105c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4020000000000200000000100000200000000010000000000000000000000000000000000000000 [0x4e80141401380c9009312800201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4020000000010010120000100800200000000000000000000020000000000000000000000000000 [0x430013e0f50093a400d700d31380c91c40401000] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000010000000000000000000000010000000000000000 [0x13f004a01000200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x6002080018000000000020000000004000000000000000000000000000000000000000000000200 [0x12d0053a49c024e517009183a4c20240401000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x6000000008000000000020000000000000000001000000014000000000008000000000000000000 [0xe9270024e87c0093945c7a12c0400c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x6000000000000000000020002000000000000000000100200000000200000000000400000000200 [0x139004e90045d0b8024e8d9230810240501000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x6000000000000000000020000001000000000010000000000000000000000000000000000000200 [0x139004cc280024e8e90240300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x6000000000000000100000000000000000000000000000000000000000000010000020000000200 [0x13a00539100023e0290240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x6000100000000040000000000001000000000000000000004000000000008000000000000000200 [0x4e8014e4014a102330031e84b0240301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x6000000008000000004000000000000000004000000000000000000000000010000020000000200 [0x45c013c8aa00939100024e8290240301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x6002000000000000100000000000004000000000001000200000000000000010000000000000000 [0x4e8013e0014b49000939308811000401000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000000000000010000000000000000000000100000000 [0x13f0047c0800200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000000000000000000000200000010000400000000000 [0x4fc400085d0b80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000000000000000000000010040000000000000002000 [0x4fc580084e0340200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000000000000000000008000000000000000000000000 [0x4fc0118c0100800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000000000000210008000000000000000000100000000 [0x13f1f0022046f0800300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000000000000050000000000000000000000000800000 [0x4fc7c0087e05c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000000000000100000000000000040000000000000002000 [0x4fc012304e0340300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000010004000000100000000000000000000000000000000200 [0x4fc012e0aa0088c0240200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000001000000000000000000000000000000000000000800000 [0x13f004b405c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000100000000000240000000000000010000000000000000 [0x13f004b02047e1000400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000020000000000200000000000000000000000000000000 [0x4fc012b4012040100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000120000000000240008000000000000000000000000000 [0x13f004ad1f8022c0811bc0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000001000000000000240000000000000010000000000000000 [0x4fc012d0012047e1000300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000001000000000000000008000000000000000000000800000 [0x2d0014fc6f05c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000010000000000000000020000000000000000000000000000 [0x13f004b81c40200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000004000004000000000000000000000000000000400000000200 [0x4fcaa0082e004c20240200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000004000000000000000000000000000010000000000000042000 [0x4c048024fcc20340300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000004000000000000000000000000000008000000000000002000 [0x12c014fcc20340300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000004000000000000000000000008000000000000000000800000 [0x4fcc20086305c0200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000004010000000000000000000000000000000000000000800000 [0x2e0014fcc205c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000004000004000000100000000000000000000000400000002200 [0x4fcaa0082e004c22300d0240400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000010000000000000000000000000000000000000000000800000 [0xc40053f05c0200800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk12
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk12 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x80000000000000400000004000000000000000000000000000000000000000000000000000000000 [0x1060053f3980200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x80000000000000000040000000000014000000000000000000000000000000000000000000000000 [0x4fc013d8c43080300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000004000000000000100000000000040008000000000000000000000800000 [0x2c07e0093f3986f05c0400800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000800004000000000000000000000000000000000000000000000000 [0xd70053f3080200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000200000010000000000020000000000010000000100000000000000 [0x4fc58008d52e0890e00400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000014000000000000000000000000000010000000000000040000 [0x13f310c200c4c0480200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000010000000000000008000000000000000000000000000002000 [0x310014fc870340300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000800000000000000000000000000000000010000000000000040000 [0x4fcd70084c0480200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000002000000000000000000000000000000000000000000000000002000 [0x13f004d90340200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000800004000000000400900000020000000000000000400000800000 [0xd70048c0053f2687100cc223c2e05c0401000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000004000000000000100000000000000000000000000000000000000000000 [0x13f004e62c00200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000004000000010000020000000008000000000000000000000000100000000 [0x13f39802310ad008870800200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000004000000010000000000000000200000000000000000000000000000000 [0xe60053f310022040100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000004000000000000100010000008000000000000000000000000000000000 [0x4fc01398a0008b021c0200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000004000000010000000000000000210000000000000010000000000800000 [0x398014fcc41f0032044005c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000004000000010001000000000000000000000000000000000000000000000 [0x4fce6008c42d00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000004000000010000120000000000050000000000000000000000000000000 [0x4fce6008c42b4022c07e1f00300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000040000000000000000000000000000000000000010000000000020000000000 [0x13f004f6004580a40200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x80000000000000400000000000000000000000010000000000000000000000000000000000000000 [0x13f005062800200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000000004100000000000000000000000000000000000008000000000000000000000000 [0x4fcfe3e00318c0100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000000100004000000000000000010000000000000008000000000000000000000000 [0x4fcf8008a0004e618c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000000100000000000000000000000000020000000000000000000000000000000000 [0x4fcf82240300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000004000000000000004000100000000000000000000010000000000000000000000 [0x3f8c2008b00053f1600200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000400000000000000000000000000000000000000000000000000000000000000000 [0x13f4180200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000004100000000000000000000000000008000000000000000000000000400000000 [0x13f21c023f8f80880300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000400000000000000000000000000000000000000000040040000000400000800000 [0x13f0045a138024182e05c0300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000000400000000000200000010000000000000000000000000000000000000000000000 [0x4fd06008d52e00200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000400000000000000000010000000000000000000000040000000000000000000200 [0x4fd06008b80045a0240200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000400000000000000000000004000000000000000000040000000000000000000000 [0x13f418aa1680400400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000400000000000000004010004000000100000000000000000000000000000800000 [0xb82a88c00d3f418c205c0400800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000000400000000000800000000000000000100000000000040000000000000000000000 [0x13f418d700c8c1680200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000400000000000800000000000000000000000000000000008000000400000800000 [0x13f004d712c024182e05c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000400000000000800000000000000000900000000000000040000000000000000000 [0x4fd0635c0323c8c1380300800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x80000000080000400100004000000000000000010000008000000008000000000000000000000000 [0x46c014fd063e003398a00088718c0201000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x80000000000010000000004000000000000000000000000000000008000000000000000000000000 [0x4fd0c008e618c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000008400000000000000000000000000000000000000000000000000000000000000000 [0x10b0053f4180200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000008004000000000000000000100000000000000000000000000000000000000000000 [0x4fcfe0090b2c00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000000400100000000000000000000000000000000000000000000000000000000000000 [0x4fd063e00300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000008004000000000000000000100000000800000000000000000000000000000000000 [0x10b2c0024fcfe23c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000000010000000000000000000000000000000000000000000000000000000000000000000 [0x13f4300200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000008400000000000000000000000010000000000000000000000000000000000000000 [0x13f0050b005062800200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000010000000000000000000000000000000000000000000000000000000000100002000 [0x4fd0c008200340200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x80000000010000000000000000000000000004000000000000000000000000000000000000002000 [0x460014fcaa0340300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000008000000004000000000000000000000000100000008000000000000000000000000000 [0x4fc012300145cf21bc0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000000010400000000000000000000000000000800000000000000000000000000000000000 [0x430014fd0623c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000008000000004000002000000000000000000000000000000200000010000020000000000 [0x4fcf20091717402364400a40300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000000010000000004020002000000000000000000100200000000000000010000001000002000 [0x460e9008f22300220440008d90900d00c043a40123081008d90900200c004fc01] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000010000000000000000000000001000000000020000000008000000000000000000000000 [0x460014fc89008b418c0200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000080000000000000000000000000000000000800000000008000000000000000400000000 [0x13f23c0246c630880300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x80000080008000000104000000000000000004000000100200000000000000010000000000000200 [0x45cf8008f22a8024fc4000927230810240401000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x80000020000000000000000000000000000000000000100000020000000040000000000000000200 [0x13f0048c13802494710240300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000000080008004100004000000000000100000000008000000000000000000000000000000000 [0x11b3f8024fce60090b3e0b021c0400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000000080008004000000000000000000000000000000000000000000000000000000400000000 [0x4fc0142c0146cfe0880300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000000080010000000000000000000000000000000000000000000000000000000000000000000 [0x4fd1b4300300400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80000080008000000000000000000004000000000000100000000000000000000000400000000000 [0x4fc0145c0149c8c008c20b80201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000020000000010000000000800004000000000000100000020000000008000000000000000200 [0x4fd0035c0349471008c22304b0240400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000080008000000000000002000004000004000000100200000000200000010000000000000000 [0x4fc0145cc2008aa2300249cd92045d1000501000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x80000100000000000000000000800000000000000000000000000000000000000000000000040000 [0x4fc014a0d70480300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80000100000000000000000000000014000000000000000000000000000010000000000000000000 [0x13f310024a0c21300300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000100000000000000000000000010000000000000000000000000000010000000000000000000 [0x4fcc4009281300200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80000100000000000000000000800000000000000000000000000000000000000000000000000000 [0x13f0052835c0200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80002000000000000000000000000000000000000000800000000000000000000000000400000000 [0x4fd2d23c030880100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80000100000000000000000000800010000000000000008000000000010000000000000000040000 [0x128004c40053f21c0235c580480301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80002000000000000000000000000004000000000000000000000000200000000000001000000000 [0x13f308024b45d0900300800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk13
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk13 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x100000000000000000004000000800200000000000000000000000000000000000000000000000000 [0x500d7008f23240200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x84000000000000000000000000000004000000000000000200000000200000010000001000002000 [0x13f308024e88117440010240340200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x80002080000000000000000000000000000000000000000000008000200000000000400000000000 [0x4fd2d009271bc5d0b80400800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x80002000000018400000000000000000000000000000000000000000000000000000000000000000 [0x10b0053f4b50c4180400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80002000000000004000000000200000001000000000000000000000000000000000000000800000 [0x4fd2d354033f8b405c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80002000000000004000000000000000010000000000000000000000000000000100000000000200 [0x13f4b4023f8b8008380240200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x80002000000000000100000000000000000000000000000000000000000000000000000000000000 [0x12d0053f3e00200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80002000000000404000000000000000000000000000800000000000000000000000000000000000 [0x4fd2d418fe23c0500400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x80002000010000000004000000000000000000000000000000000000000000000000000000000000 [0x4b4014fd183c80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80002000010000000000000000000000000100000000000000000008000000000000000000000000 [0x4fc014b4b00091818c0200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80002000080000004000000000000000000000010000000000000000000000000000000000000000 [0x13f3f8024b51b2800300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x82000000000000000000000000000000000000000000000200000000000000000000000000000000 [0x13f005392040200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80200000000000000000000000800010000000000000000000000000000000000000000000002000 [0x13f310024d4d70340300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x80200000000000000000000000200000000000000000000000000000040040000000000000000200 [0x13f00535138023545a0240300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x80200020000010010000000000800000000004000000000000000000040000000000000000002000 [0x1350050c0053f168024950035caa0340501000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x82000000000000000000004000000000001000010000008000000000000000010000000000800000 [0x4fc01398b40093921c022804005c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x82000000000000000000000002000004000000000000000000000000200000000000000000002000 [0x139004d9174024fcc20340300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x82000080000000000100020000000000000000000000000000000000000000000000000000000000 [0x4fc014e5273e0033a40100c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000000000000000000000000000000000000000000000000400000000 [0x500010880100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x84002000000000000000000002000000000004000000100200000000000000000000000000000200 [0x4fd2d2a8034e8d9230810240500800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x84000000000000000000020002000000000000000000000000000000000000000000001000002000 [0x13f0053a3a402364240340300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x84000000000000000000020000000000000000000001000200008000000000000000001000000200 [0x240014fc6f008240053a3a4810240401000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x84000000000000000004000002000004000000000000000000000000200000000000001000000000 [0x3c8014fcc20093a3645d0900400c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x86000000000000000100000000000000000000000000100000000000200000000000000000000200 [0x13f005393e002174014e88c0240301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x84002000010000000000000000000000000004000000000200008000000000000000020000000000 [0x4b401460014fcaa1bc034e8810a40301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x86000080000000000104000000000000000004000000000200000000200000000000000000000000 [0x4e4f80093f3c8aa00d3a49c811740400c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000000004000000010000000000020000000000000000000000800000 [0x50001308012807105c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000000000000000000000008000000000000000000000000400000000 [0x14021c020880100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000000000000000000000008000000000000000000000000000000000 [0x14021c0200400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000000000000100000000020000000000000000000000000000000000 [0x140004b02240200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000004000000000000000000000800000000008000000000000000000000000 [0x5008f008e618c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000000000000200004000100000000000000000000000000000100000000800200 [0x2c0013081700940354380240400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000004000000000010000000010000000000000000000000000000000000000000 [0x500013c801310012800101000] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x100000000000010000000000000000010000000000000000000000000000000000000000000000000 [0x1400050c3100200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x100000000000000210004000000000000000000000000000000000000040000000000000000000000 [0x50001400f2009051680200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x100000000000000000100000000000000000000010000000000000000000000000000000000000000 [0x1403e0022800100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000000000100000000000000000000000000008000000000000000000000000000000000 [0x500f821c0300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000020000000000214000000000000000000020000000000000000000000000000 [0x500013d40131001324c21c40301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000100000000000000000000000000008000000008000000000000000000000000 [0x3e0015008718c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000000010004000000000004000000000000000000020000000000000000000000000000 [0x50001400f2008c21c40200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000000100000000800000000000000000000000000000000000000000000000000000 [0xf80054035c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000010100000000000000000000010000000000000000000000000000000000000000 [0x500f8009002800200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x100000000000008000000004000000000000000000000000000000008000000000000000000000000 [0x5000142ce618c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000000404000004000000000000000000000000000000000000000000000000000000000 [0x140005063f8023980100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000000400000000000000000000000000000000000000000000000000000000000000000 [0x1404180200400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000008000000000000000000000000000000800000000008000000000000000000000000 [0x5008f0090b18c0200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000010000000000000000000000000000000000000000000000000000000000400000000 [0x1400050c0880200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000008404100004000000000000000000000000000000000000000000000000000000000 [0x140005063f8f800d0b3980200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000010000000000000000000000100000000808000000000000000000000000000000000 [0x14023c02430b021c0300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x100000100000000000000000000800210000000000000000000000000000000000000000000800000 [0x128004d731002500c905c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x100000000000010200100000000000000000000010000000000000000000000000000000000800000 [0x10c41402500f8008a005c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000000000010000100000100000200000000000000000000000000000000000000000000000000 [0x430013e001500e03240300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000010000100000000000000000000010000000000000000000000000000000000000000 [0x10c005403e0022800100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000000010010000000000000000000000010000000000020000000000000000000000000000 [0x5000143100008a01c40200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100000000080000400100000000000000000000000000008000000000000000000000000000000000 [0x11b00540418f821c0400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000000080000004000000000000000000000010000000000000000000000000000000400000000 [0x500012800146cfe0880300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100000000080008400000000000000000000000000000000000000000000000000000000000000000 [0x11b0050b005404180200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x100002000000000004000004000000000000000000000000000000008000000000000000400000000 [0x500013f8014b4e6008630880201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100000100000000200100000000000200000000010000000000020000000000000000000000000000 [0x12800505005403e0c900ca01c40201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100000100000000200000000100800000000000000000000000000000000000000000000000800000 [0x4a0e000940414d705c0400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100002000000000004000000000000004010000000000020000000008000000000000000000000000 [0x3f8c2008b8224025012d18c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x100020000000000000000000000000000000000000000000000000000040000000000000000000000 [0x500014c4011680100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100002000080010000000000000000000000000000000800000000008000000000000000000000000 [0x10c0054023c024b51b18c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x100020000000000000000000100800210000000000000000000000000000000000000000000000000 [0x14000531380c900cd73100200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk14
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk14 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2000000000000018000100004000000000000000000000800000000008000000000000000400000000 [0x51401430e60090b3e08f00c630880201000] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000200000011000000000020000000008000000000000000000800000 [0x51401354b8224032d06305c0300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x180000000000008000000004000000000000000000000008000000008000000000000000000000000 [0x1400053f3980242c8718c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x104000000000000010100000000000010000000000000000000020000000000000000000000800000 [0x1003e0c400d404e87105c0400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x100020100000010000020000000000000000000000000000000000000000000000000000000000000 [0x14000531005280050c3d40201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x100020100000000000000000000800000000000010000000000000000000000000000000000000000 [0x500014c4014a0d72800300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x100020000000000210000000100000010000000000000000000000000000000000000000000800000 [0x4c401400c400940414e005c0400c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x104000000000000000004000000000200000000000000000000000000040000000000000000000000 [0x500014e8f2324031680100c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x104020000000000000004000000000200000000000000000000020000000000000000000000800000 [0x1313c8025013a3247105c0500800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x104000000000000200000000000000200000000000000000000020000000000000000000000800000 [0x414015013a3247105c0500800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x180000000000000004000000000000000000000000000000000000000000000000000000000000000 [0x1400053f3f80200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000008000000000000000000000200 [0x145004630240200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x5140100400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x180000000000008400000000000000000000000000000800000000008000000000000000400000000 [0x1400050b0053f4188f00c630880201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000000000000000000020000000000 [0x1450a40200400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000010000000000000000000000000000010000000000000000000 [0xc4005451300200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000004000000000000000000000000010000000000000000000000 [0x145308021600100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000001000001000000000000000000000000000000000000000800000 [0x145004cc004b405c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000004000000000000000000000000000800000000000000000000000000000000000 [0x514fe23c0300400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000040000000000000000000000000000000000000000000000000000000000000 [0x1453d80200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000004000000000000000000000000000000008000000000000000000000000 [0x145004e618c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000800000000000000000008000000000000000000000000000000000 [0x5140135c0121c0100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000020000000000010000000000000000000000000040010000000000000000000 [0x3d401310015145a1300300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000040000000000010000000000000008000000000000000000000000000000000 [0x145004c4004f621c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000040000000000010000000000000000000000000000010000000000000000000 [0x3d8c4009451300200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000100000000000000000000000000008000000000000000000000000400000000 [0x21c01514f80880300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000010000000004000000000000000000000000000000000000000000000000000000000 [0x1450050c3980200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000400000000000000000000100000000800000000000000000000000000000000000 [0x2c0015150623c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000004020000000000210000000000000000000000000000000000020000000000000 [0x145324023f8c4008f50d40200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000008000100000000000000000000000000008000000000000000000000000000000000 [0x5140142cf821c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000010000100004000000000000000000000800000000000000000000000000400000000 [0x10c3980223c01514f80880300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000010000020000000000210000000000000000000000000010000000000000000000000 [0x14532402430c4008f51600200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000010004000000000000000000000000000000000000000000000000000000000000000 [0x5150c3f80300400] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000000000000008000000000000000000000000000000000 [0x1450052d21c0200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000080000404000000000000000000000000000000000000000000000000000000000000000 [0x46c01515063f80300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000010000000100000000001000000000000000008000000000000000000000000000000000 [0x51518008cc004f821c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000008010040000000000000200000000000100000000000000000002000000000000000000 [0x10c005453240245c98009021240201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000008010000000000000000010000000000000000000000000000010000020000000000000 [0x1170050c310025144c0d40300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000010000000000000000000200000000000000000000008000000002000000000000000000 [0x514013246f009181240200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000010000004020000000000000000000001000000000000000040002000020000000000000 [0x515180089c004f5168023f8490d40301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000010000004000000000000000000000000000000000000000000000000000000000000200 [0x3f801515180240300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000010010004000000000200000000000000000000000008000040012000000000000000000 [0x145460024306f008fe3545a00c4c1240201000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000100000000000000000000000000000000000000000000000000000000000000000000000000 [0x1454a00200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000080000000000024000000200000000000000000000000000000000002000000400000000000 [0x145004f2004f53540249c490b80301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000080000000000004000000000000000000000000000000008000050010000000000000000000 [0x14500527004f21bc02168581300301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000080000000040000000000000000000000000000000000000000010010000020000000000000 [0x12740802160015144c0d40300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000100000000000000000000000000000000000000008000000000010000000000000000040000 [0x5152800887004580480200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000100000000000000000000000000000000000000008000000000000040000000020000040000 [0x1454a00221c290084e0480200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000100000000000000000000800010000000000000000000000000000050000000000000040000 [0x51528008d7310021384c0480300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000020000000010000000000000000010000000001100000000000000000000000000000000000000 [0x145005314309c00cc42600200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000002000000018000000000000000000000000000000800000000000000000000000000000000000 [0x145430024b50b23c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000100000000200000000000000000000000000000000000000100000000000200 [0x12d005453e002354380240300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000004000000000000000010000000000000000000000000000000000000000 [0x514014b4e62800300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000010000000000000000000000100000000008000000008000000000000000000000000 [0x5150c2c0034b48718c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000080018000000004000000000000000000000000000000008000000000000000400000000 [0x145430024b50b3980346c630880300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000080000000000000000000000000000010000000000000008000000000000000000000000 [0x145280024b51b18c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000020000000000000020000000200200000000000100000000008000040000000000400000000000 [0xf535402514c9009312606f00c5a0b80201000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000200100000000000040000000800010000000000000000000000000000000000000000000000000 [0x135005454a0f600cd73100200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000200000000000000000000000000000000000000000000000000000000010000000000000000000 [0x135005451300200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000200000000000000000000000000000000000000000000000000000000000000000020000000000 [0x145005350a40200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000200000000000000000000000000000000000000000008000000000010010000000000000040000 [0x514014d40121c011604c0480301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000000010000000000000000010000000000000000000000000000012000000000000000000 [0x514014e401430c40084c1240201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000010000000000000000000000000000000000000008000010000000000400000000000 [0x145430024e4580086f0b80200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000008000000024000000000000000000000000000000000000000000000000000000000000 [0x514014e40145cf53c80300c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk15
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk15 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x200000000000000010000000000000000000000000000000000000000000000000000000000000000000 [0x14d4300200400] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2100000000080000000000000000000000000100000000008000000000000000000000000000000000 [0x500015151b008b021c0200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2080002000080010004000000000000000000000000000000000000000000000000000000000000000 [0x514014fd2d46d0c3f80500800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2080000000000000000000000000000000000000000000008000000000000000000000000000000000 [0x1450053f21c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2002020000010000000000000000000000000000000100000000000000000000000000400000000000 [0x514014e4014c498009180b80201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000080008000000000000000000000000000001000000000000000000010000000000000000000 [0x5140149c014e5170089c1300201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2080000000000000000000000000000000000000000000000000000008000000000000000000000000 [0x514014fc0118c0100c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2080000000000018000000004000000000000100000000000000000000000000000000000000000000 [0x1450053f4300242ce62c00300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2080000000000000000040000000000000000000000000000000000000000010000000020000000000 [0x13f13002514f60a40300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2080002000000008404000000000000000000000010000800000000000000000000000000400000000 [0x13f004a00052d42c8f00d45418fe0880401000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2100000000000010000000000000000000000000000000000000000000000000000000000000000000 [0x145005404300200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2100000000000000000000004000000000000100000000808000000000000000000000000000000000 [0x51401398015008f008b021c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2100000000000000000000000000000000000000010000008000000000000000000000000000000000 [0x514a00094021c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2100000000000000000100000000000000000000010000008000000000000000000000000000000000 [0x14528002500f821c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2100000000000018000100000000000000000000010000000000000008000000000000000000000000 [0x10c005403e002514a00090b18c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2100000000000010000100000000000000000000000000000000000000000000000000000000000000 [0x5150c009403e00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2100000000010000000100000000001000000000000000008000000000000000000000000000000200 [0x51518008cc005403e0870240400c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x200000000000000000010000000000000000000000000100800000000000000000000000000000000000 [0x534980090023c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000010000000000820000000000000000000000001000000000 [0x23c0122401534b80900300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2180002000000000004100000000000000000100000000008000000008000000000000000000000000 [0x4fcfe009453e0b000d404b48718c0400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2100002000000000004000000000000000000000000000000000000000000000000000000000000000 [0x500015152d3f80300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x5340100400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000200000001100000000008000000000010000000000000000000000 [0xb40054d2c002354871600300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000004000000000000900000000000000040000000400000002000 [0x534013088f0b8032304e0340300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000004000000000001000000000000000800000000000000000000000000000000000 [0x14d004cc004fe23c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000000000010020000000000000000000000000000000000000000000000000000000800000 [0x53500008f505c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000010000000000000000000000010000000000000000000000002000000000000000 [0x53500008a00f40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000010000000000000000000000010000000000000000000000000000000000000000 [0x14d005002800200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000010000000000000004000000000400900000020000000040000000000000000200 [0x14d005002680223c8c13803308710240301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000200024000000000200000000010000000000020000000000000000000000000000 [0x41401534f2324033d4a01c40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000014000000000000000000000010000000000000000000000000000000000000000 [0x534fe009002800200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000400000000000000000000000000100000000000000000000002000001000000000 [0x980f402535060900300800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x200000000100000000000000000000000004000000000000000000000000000000000000000000000000 [0x14d005283080200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x200000000000000010010020000000000000000000000000000000000000040000000000000000000000 [0x10c40002534f51680300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000000010000020000000000000000000000000000000000000040000000000000000000000 [0x43001534f51680300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000010000000000000200000010000000400800000000000040000000000000000800000 [0x10c2e002534d5168032688f05c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000010000000000000000000000000000000000000000000000008000000400000000200 [0x5350c0082e0044b0240200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000010000000000100000010000000010000000000020000000000000000000000000000 [0x5340138001430c4008a01c40201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000010010000000000200000000000000000900000000000040008000000000000000000 [0x430014008f0094d3545a00c8c12c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000010000100000100800000000000000000000000000000040000000000000000800000 [0x10c0054d3e0023805a008d705c0201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000010010000000000800004000000000000000000020000040000000000000000800000 [0x14d4310000cd7168023087105c0300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000010000004000000000001004000100000000000000000000000000000000000000000000 [0x118004fe330c200d4d2c00200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000010000000000000000000000000000000000000000000000000000000100000000000200 [0x14d00518004380240200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000010400000000000000000000000000000000000020000000000000000000000000000 [0x5350c418031c40100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000010000000000000000200000011000000000028000000000010000000000000000000000 [0x460012d001534b822403354871600301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000020000000010000000000200000000000000000000000000000000040000000000000000000 [0x49500008d50054d1380200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000020000000000000000000200000010000000000100000000000000000000000000000000000 [0x49401534d5008b82300200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000020000010000000000000800000000000000000100000000000000000000000000100002000 [0x14d0052535c024308c008200340201000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x200000002000000000004000000000000000000000000000020000000000000000002000000000000000 [0x12d3f802534890f40300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200000002000000000000000000000000000000000000000000000000000000000000000000000000000 [0x14d4b40200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000100000000010020000000000004000000010000000000020000000000000000000000000000 [0x534014a100308033d4a01c40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000100000000010000000100000000000000000000000000020000000000000000000000000000 [0x14d4a10000ce01c40200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000100000010000000000000800000000000000000000000000000000000000000000000000000 [0x5350c0092835c0200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000002000000000000000000000000000010000000000000000000000000000000000001000000000 [0x4b401534b80900300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000002000000000000000000000000000000000000100000000000000000000010000000000000000 [0x4b4980094d1000200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000002000000000000000000000000000010000010000800000000000000000000000000000000000 [0x534014b4a0008b823c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200000020100000000000000000000000000000000000000000000000000000000000000000000000000 [0x1310054d4a00200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000020000000000000104000000000200000000000000000000000000000000000000000000000000 [0x535313e0f23240500400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000020000000000000104000000000000000000010000000000000000000000000000000000000000 [0x14d3e0f200d312800200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000020000000010200000000000800014000000000000000000000000000000000000000000800000 [0x14d4c50c00d0535cc400cc205c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000020100000010000004000000000004000000010000000000020000000000000000000000800000 [0x1310054d4a0f200d0c308022807105c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000020100000000200020000100000200000000000000000000000000000000000000000000800000 [0x4c40141401535283d403380c905c0301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000200000000000000000000000000000000000000000800000000000000000010000000000000000 [0x535350088f1000200800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk16
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk16 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x200100020000000010000000000000000000000000010000000000000000040000000000000000800000 [0x14000531430025345a008a005c0201000] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x200004000000000000200004000000000014000000000000000000020000000000000000000000800000 [0x14d4e8f200d05310023087105c0300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x200000200020000000410000000000000000010000000400800000000000000040000000000000800000 [0x49506009002e0025344e009352688f05c0401000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200000200000000000400000000000000000000000000100000000000000000000002000000000000000 [0x53535418980f40500400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000200000000000000000000000001000000000000000000000000000000000002000000000000000 [0x33001535350f40300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000200000000000000000000000000000010000000100800000000000000000000000000000000000 [0x14d260024d4b823c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x200000200000000000000000000000000000000000010000000000000000000000000000000000000000 [0x14d005352800200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000200000000000000000000000200000000000000000100000000000000000000000000100000200 [0x14d4d40223001354200240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000200000000000404000000000000000000000000000020000000000000000000000000000000000 [0x135418fe00d4d2240200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000200000000000400000000000000004000000000000000000020000040040000000000100000200 [0x14d00506308024d47113803168200240301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000200020000000000000000000000000000000000400100000020000000000000000000000000000 [0x14d00525230024d49a1c40300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200002002000000000000000000000000000000000000000000000000000000000000000000000000000 [0x1390054d4b40200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200002000000000000000000000000000000000000000100800000000000000000010000001000000000 [0x980053923c4000d4d0900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000202000000000400000000000001000000000000100020000000000000000002000001000000000 [0x135004cc260022243d0094d4b5060900401000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200002000000000000000000000000001000010000010000000000000000000000000000001000000000 [0x139004cc28002534b80900300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200004000000000000000020000000800200000000000000000000020000040000000000000000000000 [0x534f50093a3247100cd71680200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200002002000000000010000000000000000000000010100800000000000000000000000000000000000 [0x534014e4a0260034b50023c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200004000000000000010000000000000200000000010000000000000000000000000000000000000000 [0x14d4e8c900d002800200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x200080000000000000400000000000000004000000000400000000020000000008000000000000800000 [0x5350612c034fcc22687105c0500800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200004020000000010000000000000000010000000000000000000000000000000000000000000000000 [0x4e801535310090c3100200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200004000100000000000004000000000010000000000000000000000000000000000000000000000000 [0x14d4a0f200d3a3100200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200004000000000010000000000100000000000000000000000000000000040000000000000000000000 [0x4e8015350c008e01680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200004000100000000010000000100000000000000010000000000020000000000000000000000000000 [0x5353a400034a0e0008a01c40200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200080000000000000000000000000200004010000000000000000020000000000000000000000000000 [0x14d0053f004d5308b81c40400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200080000000000000000000000000000004000000000000000000000000000000000000000000800000 [0x534014fcc205c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200080000000000000000000000000800000000000000400000000020000040000000000000000000200 [0x534014fc9a1c40335c5a0240300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200080200020000000000000000000200000010000000400800000000000000040000000000000000000 [0x13f00525004d52e09a00d3523c4e00c04494014fc9a23c030080053401] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200080000020000000010000000000800000000000000400000000000000000008000000000000000000 [0x534014fc9a00925400d712c0400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200080000000000010000000000000200000000004000000000000000000040000000000000100000000 [0x534014fd0c2a8033545a0800300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200080200000000010400000000000800004000000000000000000000000000000000000000000800200 [0x14d0053f00535418d705c04430c20240301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200100000000000000000004000100000000000000000000000000020000040000000000000000800000 [0x3c8015345a009403807105c0400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200100000000000000000000000000000004000000000000000000020000040000000000000000000000 [0x50001308710094d1680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200100000000000000000024000100000000000000000000000000000000000000000000000000800000 [0x534f53c803500e005c0300800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000010000000000000000000000000000050000000000000000000 [0x544c40084e1300200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000011001000000000000000000000000001000002000 [0x1512800227090008240340200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x202100000000000000000000000000000000000100000000008000000000010000000000000000800000 [0x14d00545004b021c025005805c0301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x202000000000000000000100000000000000000000000000000000000008000000000000000000800200 [0x53401514f800817004630240201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200104000100000010000000000000000000000000000000000000000000000000000000000000000000 [0x4e80153528009404300200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x202080002000010000004000000000200000000000000000020000000000000000000000000000000000 [0x14d4b402515183f8034fcd52240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000008000000000000000000000000000000000 [0x15121c0200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000200000000000000000000000100000000 [0x151004810800200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000010000008040000000000000000000000000000000 [0xa00055121c021f80100c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000001100000000008040008000000000000000000000000000 [0x151004b41f8022c0871bc0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000100000000000000000000000000010000000000800000 [0x544b00084005c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000004000001000000000000000000000000400000002000 [0x1510b8022a8900340300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000001000000000000050000000000000000000000000800000 [0x544011f0012d07e05c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000004000000000001000000008000000000000000000000000000 [0x151004c2240021bc0100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000004000000000000000000000000000000000000000000040000 [0x54401308010480100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000010000000000000000000000000000000000000000000002000 [0x151310020340100800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000004000000000000000000000000000008000000000000000000000000000 [0x151004e61bc0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000200000001100000000000000000008000000000000000000000000 [0xb000551354b418c0400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000010000020010000008000008000000000010000000100000000 [0x54401310ad008a01000221c6f0800301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000010000000000000008000000000000000000000000000000000 [0xc40055121c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000200000000000001000000000000000040000000020000000000000 [0x5a005513549c0d40400800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000800000000000000000008000000000010000000000020000002000 [0x544d71600321c290340300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000200004010000000000020000000000000000000100000000000200 [0x308012e08900951354380240400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000800004000000000000000000000000000000000000000000002000 [0x544d7008c20340200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000040000000000010000000000000000000000000000000000000000000040000 [0x544c4008f60480200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000004000000000001020010000000010000000000000000000000000000000 [0x544012d0ad008e6280021f00101000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000004000000000000000000000000200000000000000000000000000800000 [0x398015448105c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000020000000004000004000001000200000000000000000000001000002000 [0x54401240013a4c2204032a8240340301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000100000000000000000000000000008000000000000000000100000000000000 [0x3e001544870e00300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000040000000800000000000000000008000000000000000000000000000040000 [0x1513d88700cd70480200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000100000000000004000000000001000200000000000000000000020000000000 [0x30890009513e0810a40400800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk17
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk17 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000200010000000000100000000000000000000000020000000000000 [0x139004d531002544980d40300c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000080000000040024000000000000000000001000000000000000010002000000000000000000 [0x544013c8013d49c1600349d021240301000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000018000000004000002000000000000000001100000000000000000000000000000000000 [0x45c01460f224003544d92300300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000010000000000000000200000000000000100000000000000000000000000000000000000 [0x35401545182600300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000040000000000000000001000000001000000000000000000000000000000000000 [0x102005512d0022400100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000004004000000000010000000000000000000008000000000000000000000000000 [0x544013f8c4008f21bc0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000004004000000000000000000000000000000000000010010000000000000000000 [0x544013f8f2008581300200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000400040000000000000000000001000000000000000000000000000000000000000 [0x418f6009512700200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000010000000004000000200010000000001100000000008000000000000020000000000000 [0x118004d53109c00cf21bc02544980d40301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000010000000000020000000000000000000000000000000000200000010000020000000000 [0x151004e917402460400a40300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000018000000000000000000000000004000000000000008000200000000000021000000000 [0xaa1bc02545180a40345c5d0900300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000080000000000000000000000000000000001000000000000000000002000020000000000000 [0x1512700249c490d40300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000018000000024000000000200000000000000000000000000000000000000000000000000 [0x151460023d40145cf23240300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000018000000004000002000000000004000000000000008000000000000000400000000000 [0x5440145c01460f22a8033646f0b80301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000080000000000000002000000010000010000000040000000000000000000000000000000 [0x1510051b28002364b81f80300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000080000000000100000000000004000004000001000000000000000000000000401000002000 [0x545273e003308900b8032a8240340300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000080000000000000000002000000000000000000000000000000000000010000420000002000 [0x15149c2e00cd9100290340400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000080000000000100020000000000000000000000100000000000200000000000000000000000 [0xf8005513a40249c8c1740300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000000000000000004000000000000000000000000000050000000000000002000 [0x151004c2130024d44e0340300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000020000000000040000000000000000000000000100000000008000050000000000000000000000 [0x408014c4981bc035445a1600300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000002000000000000100000000200004000100000000000000000000000000000000000000000000 [0x3e0c2009514b4d52c00400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000002000000000000004000002000000000000000001100000008000000000010000000000000000 [0x54401240014b4f2230033646f1000301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000002000010000000100000000000000000000000000008000000000010000000000000000000000 [0x4b401460013e001544871600301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000020000000000040000000002000000001000010000000000000000000000000000000000000000 [0x2d00154531408d92800500800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000020000000000040000000002000000000000000000000000000000000000000000001000000000 [0x151408024c4d90900300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000020000010000000000000000000210000000000000000000000000000010000000000000000000 [0x54518310034c4c91300300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000000100000000000000000000000000000000000000000000 [0x139005512c00200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x1514e40200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000040000000000000000000000000000000000000000000000000000000040000 [0x544014d4f60480300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000000000001001000000000000000000000000001100002000 [0x545392700309001240200340300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000001000010000000000008000000000000000000000800000 [0xb4005514e4a000c6f05c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000000100010000000010000000000000000000000000000000 [0x1514e4a000cb01f00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000010001100000000000000000000000000000000000100000000 [0x139005512c002310b40800300c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2000004000000000000000000000000000004000004000000000200000000000000000000000000000200 [0x544014e8012a801308810240301000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000002000080010000040000000000000200000000000000000000000000010002000020000000000000 [0x118004c9005514e45800d27408490d40401000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000400040000000000000000000010000000040000000000000000000000000000000 [0x139005513d8a000d061f80200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000004000000000000020010000008000000000000000010000000000000000 [0x151004ad004e6280024e4871000301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000002000000000000000001000000000000000000000000001000002000 [0x1514e40224001364240340300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000040000000000000001000000000000000000000000000000000000100000000 [0x4e401544f6008b40800200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000000018000000020000000000010000000000000000000000000050000000000000000000000 [0x13945c0254518310033d45a1600300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000010000000100000002000000000004000000000000008000000000000000020000000000 [0x460014e4f8008aa1bc02544d90a40301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000080000000040000000000000010000000001000000000000000000000000000000000000 [0x1514e40246c013d8b82400300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000002002080010000000100000000000000000000000000000000000000000000010000021000002000 [0x1514b4024e527460400a4053e0240340300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000002002000000000000004020000000000000000000001100000000000000000010000020000000000 [0x139005513a4024b4f223003240400a40301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000080018000000004000000000000000000000000000000008000000000000000400000000000 [0x151460024e5173c80349c6f0b80300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002002000000000000100000000000004000000000000000000000000000000000000000000002000 [0x139005514b4023e0c20340300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000002020000000000000004000000200000000000001000000000000000000002000020000000000000 [0x1514e4024c4f227003354490d40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002020000000000000000000000000000010000011000000000000000000000000000001000000000 [0x4e4a0009514c49c00cb80900200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002020000000000000020000000200000000000001000000000000000000010000000000000000000 [0x54539008f5354024c49c1300300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000080000000000000000000000000000010000120000000000200008000000000000000000000000000 [0x5453f008c42b4022c0811bc0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000006002080000000000000000000000000000004000000000000008000000000010000000000000000 [0x544014e8014b4aa0093949c6f1000401000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000004000000010000000004020000000000000000000000000200000000000000000000400000000000 [0x3c8014e8e920403545180b80300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000004000000000000000000020000000000000000000000000000000000000000000000001000000000 [0x544014e8e90900300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000006000000008000000000020000000000000000000001000000000000200000000000401000002000 [0x1514e40245ce9008901742e00c24034020113945c025442e008900340200c004e801] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000080000000000000000000000000000000001000000000000000008000000000000000000000000000 [0x544b40093f1bc0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000080000000000000000000000000000000000000010000000240000000000000000000000000000000 [0x4fc01544a0008811f80200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000080000000000000000000000000000010000000000000000010000000000000000000000000000000 [0x544014fcc41f00300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000080000000000000000040000000000010000000000000000000000000010000000000020000000000 [0x13f004f631002544580a40300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000080000000000000000000000000800010000000000000000000000000000050000000000000000000 [0x5453f35cc40104e1300200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000080000000000000000000000000800004000000000000000000000000000000000000000000000000 [0x544d70093f3080200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000080000000000000000000004000000000000000000000008000000000000000000000000000800000 [0x15121c024fce605c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000080000000010000000000000000000000000000000001100000000000000000000000001000000000 [0x13f240025448c009180900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000080000000010000000000000000000000000000000000000000000000010000000100000000000000 [0x46001160015453f0e00300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000080000000010000000100020002000004000000000000100000000000000000000000000000000200 [0x13f3e002460e900951364023088c0240301000] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk18
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk18 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000000001000000000000000020000000000000000000000000000800000 [0x330015488905c0300800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2002000000000010000000020000000000000000000001000000000000000010002000000000000000000 [0x15100545004f52705800d181240201000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000084000000010000000004020000000000000000000000000200008000000000000000020000000000 [0x545180093f3c86f00d3a3a4810a40400c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000080200100000000000040000000000010000000000000000000000000000040000000020000000000 [0x4fc014a0013104e009514d4f60a40401000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000080002000000000004000000000001000010000000000000000000000010000000000000000000000 [0x4fc014b4fe33003544b81600300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000080002000000000000004000002000000000000000000000200000000000000000000000000000000 [0x4fd2d3c803544d92040300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x2000080000100000000000000000000000000000000000000000000000000010010000000000000000000 [0x544014a0014fc581300300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000080200000000000000000000000000010000000000000008000000000010040000000000000000000 [0x4d4014fcc40095121c581380400c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000082000000000000000000000000000010000000010000000040000000000000000000000000000000 [0x13f005514e4a000cc41f80200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000082000000000000000000000000000000000000000000000200008000000000010000000000000000 [0x5453f009392046f1000400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000082000000018000000000020000000000000004000000000000000000000000000000020000000000 [0x1514e4024fd182a80345ce90a40300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000800000000000000000008000000000000050000000000000000000 [0x1450055135c0221c4e1300300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000084002000008000000000000002000000000000000001000000000000000000000000000000000000 [0x151005170053a364024fd2d2400301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000084000080000000000100000002000000000000000000000000000000000000000000000000000200 [0x1514fcf800d3a49cd90240400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000100002000000000004000000000000000000000000000008000000000000000000100000000000000 [0x545404b4033f8870e00300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000040000000000000000000000000000000000000000050000000020000000000 [0x1510044e13002514f60a40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000040000000000000000000000000000000000000000010000000020000040000 [0x151005453d82900c4c0480200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000004004000000000200000000000000000000008000040010000020000000000000 [0x151004f23246f00cfe168025144c0d40301000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2200000000000010000000000000000000000001000000000000000000000000000000000000000000000 [0x460015454d2d00300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2002000020000000010000000000000000000000000001000000000000000010000000000000000000000 [0x51531430035449c1600300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000100000000000000000000800000000000000000008000000000000040000000000000002000 [0x151005450052835c0221c4e0340301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000018000000004000000000200000000000100000000008000000010000000400000000000 [0x145005183c80245c98008c91bc4c0b80401145005173c8023246f1300300c0054401] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000020000000000000000000000000000000000001000000000000000000000000000400000000000 [0x145005514c49c0b80400800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002000200100000000000000000000000000000000000000008000000000010000000000020000000000 [0x4d401515280095121c580a40400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000200000000000000000000000000000000000000000000000000000010040000000020000000000 [0x5144e009514d4580a40400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002002000000010010000000000000000000000000001100000000008000000010000000000000000000 [0x1450050c2700254539460980106f1300201000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000000000000000000000000000000000000000040000000020000042000 [0x4e04802548290340300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2200180000000000000000000000000001000000000000000008000000008010000000000000000800000 [0x14d004cc0053f21c025454018c5805c0501000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2200080000000010000000000000000200000010100000000000000000000000000000000000000000000 [0x13f460025454d354b82c00500800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000000000000000000000000000000000000000000000000020000040000 [0x1520a4020480100800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000000000010000000000000000000000000000000000000020000040000 [0xc4005520a4020480100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000000000004000000000000000200000000000000000000000000000200 [0x54801308810240300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000000000010000000000000008000000000000040000000000000000000 [0x548c4008871380200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x4000000000080000000000004000002000000000004000000000000000000000000000000000000002000 [0x127005523c802364aa0340300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000004000000000000000000000000000008000000008000000000000000000000000 [0x548fe0088718c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000040000000000000000000000000000000000000000000000000020000000000 [0x548f60a40300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000000800000000000000000008000000000000010000000000000002000 [0x152004d70044c004870340201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000000800000000000000000000000000000010000000000000000000000 [0x152004d71600200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000000000002000000000004000000000200008000000000010000021000000000 [0x548011bc01204400a403364aa0900301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000100000000000000000000000001100000000000200000000000020000002000 [0x3e0012405d00952230290340400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000040000000000010000000000000000000000000000000000000000000000000 [0x548f63100300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000000100000000000000000004000000000200008000000000000000400000000000 [0x548013e0012a8810086f0b80201000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x4000000000000008000000004000000000000000000000001000200000000000000000000020000002000 [0x45c013c89000952204290340400c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000008000000000000000000000000000000001000000008000000000010000001000000000 [0x900046f10002549170900300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000000000004000000000201000000000000000020000000008000000000000000000000000 [0xfe004d522402548cc18c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000008000000000000002000000000004000000000200000000200000000000021000002000 [0x45c5d009522042900cd92a8240340400c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000000010000000100000000000000000000000000000000000000000000000000000000000000 [0x152460023e00100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000010000000000000000000000000000000000000000000000010000000000000000000200 [0x16001549180240300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000000010000000100000000000000000000000000020000000008000000000000000000000000 [0xf8224025491818c0300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x4000000200000000000000000000000000000000000000000000000000000000010000000000000002000 [0x1520044c005350340200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x4000000002000008000000000000000000000000000000000000200000000000000000000020000000000 [0x4b40145c01548810a40300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000100000000000000000000800000000000000000000000000000000010000000020000002000 [0xd70052813002548290340300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000000100000000000000000000000004000000000000000000000000000040000000020000000000 [0x4a0c20084e005520a40200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000002000000000000000020002000004000004000001000200000000000000010000000000002000 [0x12d004d9004e92a89000cc220440034040112d004d92a802308901000300c0054801] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000000002000010000000000020000000000000000000001100000000000000000000000400000000000 [0x548e90092d23002460900b80300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000002000008000000004000000000000000000000000100000000000000000000000000000000200 [0x12d005173c8025488c0240300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000000200000000000000000000000000000000000000000000000000000000000000000000000000000 [0x548014d40100800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x4000002000000000000000004000000000000000000000000000200008000200000010000400000000000 [0x1523c8024e481100031bc5d0b80300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000000200000000000000000000000800010000000000000000000000000000040000000000000000000 [0x13535c02548c41380300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000000200000000000000000000000000004000000000000000000000000000040000000000000000000 [0x152004c2005351380200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000002000000000000000000000000000000000004000000000000000000000000000000000000002000 [0x15200539004aa0340200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000002000080008000000000000002000000000004000001000000000000200000000000000000002000 [0x1520053945c0249cd9174032a8900340301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000002000000000000000104000000000004000000000000000200000000000000000000421000000000 [0x308014e4f83c8810a4055482e0900300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000002000080010000000100020000000000000000000000000000000000000000000000000000002000 [0x4e52700952460e900cf80340200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk19
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk19 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x6000000000000000000000000000002000000000004000000000000008000200000000000001000000000 [0x15200551004aa1bc023645d0900301000] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x4000080200000000000000000000000800014000000000000000000000000010000000000020000000000 [0x5480135c014fcc4308034d4580a40301000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x4000004002000010000000000000000000000000000000000100000000000200000010000021000000000 [0x1520052d230024e8400a4034605d0900301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x4000004000000008000000000000002000000000000000000100200000000000000000000001000000000 [0x45c015488c204034e8d90900300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000004000000000000000000000000000004000000000000000000000000200000000000400000002000 [0x548014e8011742e008c20340201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000004000000000000000000000000000000000000000001000000000000000000010000000000000000 [0x1520053a004901000200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x4000002002000000000000000000002000004000000000001100000008000000000000000020000000200 [0x30890009391bc023648c0a409010044b40130890008d91bc0200cd90052d24002008004e40154801, 0x4b401] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000004000000000000000000020000000000000004000000000200000000000000000000000000000000 [0x548014e8013a4aa2040300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000004000000010000000004000000000000000000000000000200008000200000000000400000000200 [0x549183c8031bc5d0b8034e8810240300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000004000000008000000004020000000000000000000000000000000000000000000000020000000000 [0x4e8f20095245ce90a40400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000004000080000000000000020000000000000000000001000000000000200000010000400000002000 [0x1520053a3a40249c5d0b803240400340301000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x4000080000080000000000000000000000000000000000000100200000000000000000000000000000200 [0x5493f00927230810240400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4000080000000000000000000000000000000000000000000008000000000000050000000000000040000 [0x1520053f21c021384c0480300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000004002080010000000100020000000004000000000000000200000000000000010000020000002200 [0x14033a4013080d00802001270052d4b40149cf8008c21000200d2d004f830802008004e80154802, 0x49c014e8e9009183084000cf82042903409014044e8e9009183084000cf82042903409] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000080000080000000000000000000000000000000000000000000000000200000000000401000000000 [0x5493f009271742e0900400800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4000080002000000000000000000000000000000000000000100000000000000000000000000000000000 [0x5493f0092d2300200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000080002000000000000000000000000000000000000000000000000000010000000000000000000000 [0x4b4015493f1600300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4000080002080000000000000000000000004000000000001000000000000000000000000021000000200 [0x1520053f308024b42400927240290240401000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x4002100002000000000004000000000000004000000000000000000000000000000000000000000000000 [0x152005404b402514fe3080300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x4002000000000000000000100000000000000010000000000000000000008010000000000000000800000 [0x3e001514b80095218c5805c0400c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4002000000000000000000000000000000014000000000000000000000000000000000000000000042000 [0x51401548c400812004c20340201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4000082000080000000000100000000000000000000000000000000000000000000010000400000000000 [0x1520053f3e0024e440009270b80201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4002000000000000000000040000000000004000000000000008000000000000010000000020000000000 [0x54801514c2130033d8870a40300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x4002080000000000000000000000000000000000000000000000000000008010000000000000000000200 [0x1450053f16002548630240300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4002000200000000000000000000000000010000000000000000000000000010000000000020000002000 [0x145004c400552160024d4290340301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4002080000000000000000040000000000000000000000000000000000000010050000000000000000000 [0x5493f009453d8021604e1300300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x4200100002000000000000000000000200000010100000000000000000000000000000100000000800000 [0x1520054d4b4b000cd52e03800d4005c0201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x4200080002000000000000000000000001004000000000000020000000000010000000000000000800200 [0x4b4cc0094d224025493f16017010c20240201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x4200000002000000000000000000000000004000000000000000000000008000000000000000000000200 [0x14d4b40230801548630240300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x4200100000000000000004000000000000004000000000000020000000000000000000000000000000200 [0x140005523f80253489008c20240201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x6000000000000000000000000000000000000000000000000000000000000010040000000000000000000 [0x54801544581380300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x6000000000000000000000000000000000000000000000000000000000000000000000000020000000000 [0x152005510a40200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x6000000000000000000000000000000000004000000000000000000008000200000000000420000002200 [0x151004c20046f1742e00d520a40d0240401000] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x6200000000000000000000100000000201000010100000000000000000000000000000100000000000000 [0x548cc0094d3e0b000d51354b80e00400c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x6000080002000010000000100000000000004000000000000000000000000000000000000000000000200 [0x548014b4015453f460033e0c20240301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x6000000000000010000000004020000000000000000000000000000000000000000000000000000002000 [0xf200551460e900d520340200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x6000000000000010000000000000000000000000000000000100200000000000000000000000000000200 [0x5491800951230810240400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x6000000000000000000000100000000000000000004000000000000000000000000000000000000002200 [0x54801544012a8013e00d0240301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x6000000000000010000000000000000200000000000000000020000000008000000000100000000800200 [0x118004890055218c1700d51354380240401000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x6000002000000000000000104000000000000000000000000100000000000200000000000021000000000 [0x545393e003548f2230290105d0900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x6000000200000000000000040000000000000000000000000000000000000000000000000000000000000 [0x54801545353d80300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x6000080000000000000000000000000000004000000000000000000000000000000000000020000002000 [0x1510053f30802548290340300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x6002000000000000000000100000000000000001000000000000000000000010000000000000000800200 [0x152005511601700d453e0b40240400c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 6 0x6000086002080018000000104020002000004000004000001100200008000200000010000421000002200 [0xd273646f1744001404308012a8900086f1744000c0330890008aa1bc02008004e8015440154806, 0x1bc5d100032a82403403010c2005171bc022a8900340300c004e8015453a005393e0c200d2d2a890, 0x308041bc2e0093f2a89003404011180053945c6f00cf83080d00c030012d0053a45cf2008c224002, 0x364810340300800460014b539005173a4021742e090033648c2042902405010004fd180053945cf8, 0xb824014c20340900c04000f23e00145ce9308034e5271bc40010d920429034090140445cf81bc03, 0x3e0c200ce92a89000d391bc4000d274605d0b824014d9230810a40d02406014e900440005273645d, 0x117] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x6000084000000000000000004000000000000000000000000000000008000000000000000000000000200 [0x152005510053f3c86f00d3a0240201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x6000100000000000000000000000000000000000000000000020000000008010000000100000000000000 [0x1515006316004548890e00300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x6002080000000000000000000000000000000000000000000000000000000000010000000000000000000 [0x15200551005450053f1300201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x6002000200100000000000040000000000000000000000000000000000000010000000000000000002000 [0x54801514f6009514d45800d280340201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x6002180000000000000004000000000000000011000000000000000000008000000000000000000000200 [0x500015493f009453f8b800d512d0630240401000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x40000000020000080000000040000000000000000000000001000000000000000000000000000000002000 [0x1310051b3d802558900340300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000440000000002000000000000000000000000000000000000000000001000000000 [0x4180155902008d90900200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000400000000000000000000000000001000000000000000000000000000000002000 [0x41801558900340300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000040040000000000000000000000000000000000000000000000000000000000000 [0x559023d80300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x40000000000000000000400040000002000000010000010000000000000000000000000000000000000000 [0x156418023d8b8008d92800200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x40000000020000000000040000000000000000000000000000000000000000000000000000000100000000 [0x4c401559020800300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x40000000000000080000000040000000000000000000000000000000000000000000000000000100000000 [0x15646cf60800400400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x40000000020000000000040000000002000000000000000001000000000000000000000000000000000000 [0x55801408d9009312400200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x40000002000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x558014e40100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x40000000200000000000400000000000000000000000001000000000000000000000000000000100000000 [0x418014d49c009560800200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x40000000200000000000000000000000000000010000000000000000000000000000000000000000000000 [0x156005352e00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x40000000220000000000400000000000000000000000000001000000000000000000000000001000000000 [0x156005354c49000d060900200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x42000000200000000000000040000002000000001000010001000000000000000000000000000000000000 [0x15600551364b400d353d8a02400400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x40000002020000000000000000000000000000000000000001000000000000000000000000000000000000 [0x15600539005312400200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x42000000200000000000040000000000000000000000001000000000000000000000000000000000000000 [0x156005514d5022700400800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk20
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk20 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x800000000000080010000000000024000000000000000000000000000000000000000000000000000000200 [0x15b00527005183a4e60240400c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000040000000000001004000000000000000000000000000000000000000000000200 [0x1023300256cc20240300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000000004000000000000000014000000000000000000000000000000 [0x56c013087c1e80300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000000000000000000400100000000000000000000000400100000000 [0x56c012688c0082e0800200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000000000000000000000000004000000000000000000000000000000 [0x15b1e80200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000000000000000000000000000000000010010000000000000040000 [0x56c011604c0480300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x42000002220000000000000000000000000000000000001000000000000000000000000000000000002000 [0x15600539005514c49c00d350340201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000000000000000000000008000000000010000000000020000040000 [0x56c0121c29008580480200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000000000000004000000000000000000000040000000000000000200 [0x2a84e0095b0240200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000000000000000010000000000000000000000000000000000000000 [0x56c012800100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000000004000000000000000000000000040008000000000000000200 [0x5a0055b3084b0240400800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000200004000000000000800000000000000000000000400000002200 [0x3540123c2e0095b3080d0240400c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000001004000000000000000010000000000000000000000000000000 [0x56c01330c21f00300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000000010000000000000000000000000000000000000000000040000 [0x15b310020480100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000000000000200000000004000400000000020000000000000000000000800000 [0xd50055b2a8022687105c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000040000000800004000000000000000000000000010010000000000000000000 [0xd7004f63080256c581300300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000040000000000000000000000000008000000000000040000000000000042000 [0x15b004f60480221c4e0340300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000000040000000800004000000000000008000000000010010000000000000000000 [0x56cd7008f63080221c581300300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x800000000000000018000000000000000000000000000001000000004000000040008000000000000000000 [0x56c9c009181680245c7a12c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x800000000000000000010000000000000000000000004000000800000000000000000000000400000800000 [0x56d0c2a80323c2e05c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000000000000000008040000000000000000000000010000000000000000040008000000000000000000 [0x15b408022805a0090b12c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000000040000004000000000000000000000000000000000000000000000000000000000 [0x15b408023980100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000010000000000000000000000000000000000000000000000048000000000000002200 [0x10c0044e12c0256c0d0240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800000000000000008000000000020000000004000000001000000000000000000008000000000000000000 [0x56c0145ce93089c12c0500800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000000010000000000000200000000004000000000000020000040000000000000100002000 [0x430013540156caa168031c4200340301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000000008000040000000000001000000000000000000000000000000000000000000000000000 [0x15b00517005023300200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x800000000000020000000010000000000a00004000000000400000000000000000000000000000100000000 [0x56c01494d70090026802354c20800301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000000000020000000000000000000800004000000000000000000000000000008000000000000000000 [0x12535c0256cc212c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000020000000000000000000000004000000000400800000000000000008000000000000002200 [0x9a23c024944b0095b3080d0240400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000020000000010000000000800000000004000000000000000000000008000000000100802000 [0xaa005254004b00cd705c0256c200340301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800000000000080000008040000004000001000000000001000000004000000000008000000000000000000 [0x15b00527408cc00ce62700242c7a12c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000080000008040000000000000004000000010000000000000000000000000000000000000000 [0x12742c0256cc2009022800200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000080008000000000000000000000000000001000000000000000000000000000000000000200 [0x56c0145c9c009270240200c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x800000000200100000000000000000000800000000000000000000000000000000000000000000000002000 [0x1350055b4a0d70340400800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x800000000002100000000040000000000000000000000000000000000000000000000000000000000000000 [0x4b40156d284080300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x800000000000100010000000000000000000004000000010000000000000000000000000000000000000200 [0x15b0052828002460c20240300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000000000100000000000000000000000004000000000000000000000000000000000000000000042000 [0x120055b4a0c20340400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000100000000000000000000000004000000000000000000000000000000000000000000000000 [0x56d283080300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000000100000008040000004000000004000000000000000000000000040000000000000000000000 [0x102004e60055b4a0c200d0b1680201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800000000002000010000000000020000000000000000000000000000000000040008000000000000000000 [0x12d0055b16802460e912c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000002000000000040000000000000000000000000000000010000000000000000000000000000000 [0x56d2d009021f00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000002000010008000000000000000000000000000000000000000000000008000000000000000200 [0x15b4b4024600142c4b0240300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x800000000200000000000010000000000000000000000000000800000000000040040000000000100000000 [0x400014d48f1380356c5a0800300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000000200000000000000000000000000004000000000000008000000000000040000000000000040000 [0x15b004c221c024d44e0480300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000200000000000000000000000000000000000000000000000000000000010000000000000000000 [0x1350055b1300200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000200000000000000040000000000000000000000000000000000000000040000000000000040000 [0x56c013d8014d44e0480300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800000000200000000010000000000000000000000000000400100000000000000000000000000000000000 [0x4d40156d0c0089a2300200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000000200000000000400000000000800000000004000400000000020000000000000000000000002000 [0x56d0635caa01135268710340400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000000200000000010000000000000000004000004000400000000000000000048000000000000000200 [0x4d49a0090c2a84e00d5b3084b0240400c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x800000004000080000000000000020000001000000000000000000000000000000000000000000000000000 [0x56c0149c014e8e93300300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x800000004000000000000000000000000000004000000000000000004000000000008000000000000000200 [0x4e80156cc21e84b0240500800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000002000080000008000000004000000000000000001000000000000000040000000000000000000200 [0x15b4e4023989c0092742c5a0240400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000002000000000000040000000000001000000000010000000000000000040000000000000000000000 [0x15b4e402408cc008a01680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000002000080008000000000000000001000000000001000000000000000000008000000000000000000 [0x56c0149ccc0093945c9c12c0400c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800000004000000000008000000000000000004000000000000000000000000000000000000000000000000 [0x4e90b0095b3080200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000004000000000000040000020000000000000000000000000000000000000000000000000000000000 [0x4080156d3a3a40300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000004000000000008000000024000000000000000001000000010000000000000000000000000000000 [0x15b0050b004e93989c00d3a1f00201000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x800000006000080000000000000000000000000000000000000000000000000000000000000000000000000 [0x56d3a0093949c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000004002080010000000000020000001004000000000000000000000000000008000000000000000200 [0x15b4b4024e92733003460e93084b0240500c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000004000100000008000000004000000000000000000000000000000000000000000000000000000000 [0x15b4a0024e90b3980300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000006000000008000000000004000000000000000000000000014000000000000000000000000000200 [0x56c014e5170093a398021f07a0240301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800000006002180000000000000004000000000000000011000000000000000000008000000000000000000 [0x4a0014e9270092d398a000d5b4e49c12c0401000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000006002000000008000000000000000004000000001000000010000000000000000000000000000000 [0x4e8014e50b0095b4b49c00cc21f00201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000080000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x15b4fc0200400] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk21
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk21 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x5740100400] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x800200000000000000010000000000000200000010000000000800000000000040008000000400000000000 [0x10c0055b2e08f00d4d3545a00c4b0b80201000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x800000080000100000000000040000000800000000000000000000000000000000040000000020000000000 [0x13f0052835c0256c4e008f60a40201000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x800000080000000000000410000000000800000000000000000000000000000000000000000000000000000 [0x56d3f4190035c0500400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000080000000000000010000000000000004000000000000800000000000000000000000000000002000 [0x23c0156d3f400c20340500800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000080000000000000000040000000800000000000000000000000000000000000000000000000000000 [0x3d80156d3f35c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x800000080000000000000000000000000000004000000000000000000000000010000000000000000002000 [0x580055b4fcc20340400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000080000000000000410000000000000000000004000400000000000000000000000000000000000000 [0x56d060093f400aa2680400800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800000080000020000000000000000000000000000000000000900000000000000000000000000100000000 [0x4fc014940123c8c0095b0800201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800000080000000000000410000000000a00000000000000000800000000000000040000000000000800000 [0x10035c023540156c4e0093f4188f05c0401000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800000080000020000010010000000000000004000004000400000000000000000000000000400000800200 [0x1250053f400aa268040b8170095b430c20240401000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x800002080200000000000000000000000000010000000000000000000000000000000000000000000042000 [0x1450055b4fcc400c12005350340201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800002000000000000000000000000000800000000000000000000000000000000000000000000000000000 [0x1450055b35c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800002000000000000000000000000000000000000000000000000000000000000040000000020000000000 [0x56c4e009450a40200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800002000200000000000000000000000000000000000000000000000000000000000000000000000000000 [0x56c01514014d40100c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x800200000000000000000010000000000000000000000000000000000000000040008000000000100000000 [0x5350012c0356c5a0800300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800200000000000000000000000000000000004000000000000000000000000040000000000000000000000 [0x56cc20094d1680200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800200000000000000000010000000000000000000004000000800000000000000000000000000000000000 [0x14d2a80256d0023c0300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x804000000000000000000000000000000000000000000000000000000000000000000000000000000002000 [0x15b005520340200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x800200080200000000000000000000000000000000000000000000000000000000008000000000000800000 [0x15b4fc025344b0093505c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800200000000000000010400000000000000004000000000000000000020000000000000000000000802200 [0x15b0054d4300241817008c21c40d0240401000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800200000000000000010000000000000800000000000000000900000000000040000000000000100800200 [0x2300223c170095b16820024040108c0048f05c0256c200240300c8f23002080010080035c0153401, 0xd70050c] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x800200000200000000010400000000000000000000000000000100000000000000000000000000100000200 [0x14d4d50600d0c2300256c200240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x802000000000100000000000000000000000004000000000000000000000000010000000000020000000000 [0x56d2830803544580a40300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x800200080200000000010000000000000000000000000000000000000000000000000000000000000002000 [0x56d3f43003535350340300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x802000080200000000000000000000000000000000000000000008000000000010000000000000000040000 [0x56c015453f21c034d4580480300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x804000080000000000000000000000000000000000000000000000000000000010000000000000000000000 [0x56c015493f1600300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x804000000000000000000000000000000000000000000000000000000000000010000000000020000000000 [0x56c01548580a40300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x804000000000000000000000000000000000000000000000000000000000000000000000000000000040000 [0x56c01548010480100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x804000000000000000000000040000000000004000000000000000000000000000010000000020000002000 [0x3d80156cc213003548290340300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x804002000000000000000000040000000000000000000000000000000000000000000000000000000000000 [0x15b00552005453d80200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x804002000000000000000000000000000800000000000000000000000000000000010000000000000002000 [0x152005451300256cd70340300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x806000000000000000000000040000000000014000000000000000000000000010000000000020000002000 [0x15b004f6310c200d5116002548290340301000] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000000010000000000000000000000000000000000800000 [0x574c4008a005c0200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000001000000000000200000000000000000000000000000000 [0x15d004b42040200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000400000000000000000048000000000400000000 [0x2680112c015744e0880300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000008000000000000000000000000000000000 [0x5740121c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000050000000000000000000000000000000 [0x15d0047e1f00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000020010000000040008000000000000000000 [0x1f0012245a0095d12c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000020000000000010008000000000010000000000800000 [0xad0055d1f0021bc4005c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000001400000000000000000000000000000000000000 [0x15d0049c2680200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000100000000000210008000000000010000000000000000 [0x5747c008b02046f1000400800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000000000000000000000000040000000000001000000000 [0x574c40085a0900200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000001100000000000000000000000000000000000100000000 [0x15d004b0004b40800200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000001020010000000200008000000000010000000000800000 [0x574012d0ad008a0004811bc4005c0401000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000004000000010000000000000000040000000000000000000000 [0x574c2008a01680200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000000000000000040000000000000000000000000000000 [0x15d004c41f80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000000000000000000020000000000000000001000000000 [0x574c4008710900200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000000000000000050000000000000000000000000000000 [0x574013107e1f00300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000002000000000000000400000000020000000000000000001400000000 [0x574d9268031c4240880300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000100010000000200000000000000000000000000000000 [0x574c4008a0004b02040200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000020010000000000000000000000000000000100000000 [0x15d310ad00ca00800200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000020000000008040000000000000000000000000000000 [0x5740121c01310ad1f80300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000010000100000000008200000000000000000000000000000000 [0x574c400887004b02040200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000200000000001000000000000000000000000000000000000000 [0x15d004c92700200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000200000000000000000010000000000000000000000400000000 [0x3247c0095d0880200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000200010000000000000000000000000000010000020000000000000 [0x57401354c40084c0d40200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000004000000000000020000000000040008000000000010000000000000000 [0x15d398022b47e0086f1000200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000100000014000000010000000000000000000000000000000000000000 [0x38001574c4308032800100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000002000000000000001000000000000000000008000000000000000000 [0x574d90089c12c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000004000000000000000000000000200008000000000000000000000800000 [0x15d398022046f05c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000004000000000000000000010000000000000000000000000000000000000000 [0x574013c8012800100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000004000000000000000000000000000000000000000000000000000000000000 [0x574013c80100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000004000000000004000000000000000000000000040000000000000000000000 [0xf2004c20055d1680200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk22
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk22 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2000000000000000008000010000000000000210000000001000020010000000000008000000001000000000 [0x40001270890095d3107c00d173244b0900401000] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000050000000000000000000000000000000000000000000000000000000400000000 [0x409000095d0880200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000010000000000000200000000000000000000000000000040000000000400000000 [0x40001324015744e0880300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000104000000000204000000000000000000020000000000000000000000000000 [0x15d004f2004f8324c21c40400c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000100000000000200000000000000000000020000000000000000001000000000 [0x15d004f8324710900400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000100000000000010000000000000000000000000000000000000000000000000 [0x15d004f83100200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000100000000000000000000000000020000000000000000000000000000000000 [0x15d004f82240200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000100000002000010000000000000020000000000040040000000000000000000 [0x574d9008f8310022245a1380300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000004000000000001000000000000000000000000000000000000000000000000000 [0x15d004fe3300200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000004000000000000004000000000000008000000000000000000000000000000200 [0x574013f801308870240300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000004020000000200000000000000000000000008000010000000000000000000000 [0xfe0055d1bc023d4d51600300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000040020000000000000000000000100000000000000000002000000000000000000 [0x3d40157498009021240200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000010000000000800000000000001000000000020000040000000000001000000000 [0x100004d727002574710085a0900201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000010000000000800000000000000000000000000000000000000000000400000000 [0x15d00500004d70880200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000010100000000800210000000000000000000020000040000000000000000000000 [0x57401400c4008f83247100cd71680201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000040100000000000000000000000000000000000000040000000000000400000000 [0x408015745a008f80880200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000040100000000000000000000000000000000000000000000000000000400000000 [0x57502008f80880200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000040100000002000200000000000000000010000000000008000000000000000000 [0xf8004d90055d4087c00cc912c0201000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000000000000000000000000000001000000000000000000040000000000000000000 [0x45c9c0095d1380200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000210000000000800004000000010000000000020000040000000000000000000000 [0x4140140001574c21c40335ca01680301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000050100000002800000000000000000000000020000000008000000000000000000 [0x1023e002574d91c403400d712c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000050000000000000010000000000000000000000000040008000000000000000000 [0x102310025745a0090012c0200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000200000000100000204000000000000000000000000000000000000000000000000 [0x15d41402380c93080300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000010010004000000000200000000000000000000000000000000000000000000000000 [0x5740143100008f23240200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000010004020000000000000000000000000000000000000000002000000000000000000 [0x15d430f500cfe1240200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000000000000000000000000000000400000040000000000000000000000000000000 [0x5749a009171f80200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000000000000000000200000000001400000000000000000008000000000000000000 [0x5749a009173249c12c0400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000000000000000000010000000000000000000000000000000000000400000000000 [0x45c01574c40b80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000000000000000000000000000001000000010000000040040000000000400000000 [0x9c005171f002168015744e0880301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000000000000000000010000000000000020040020000000000000000001400000000 [0x5740145c01310891f8031c4240880301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000000000000000800200000000000000020010000000040000000000000000000000 [0x5740145cc91f00335c891680300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000000000000000200000000000001100000000008000050000000000400000000000 [0x2606f009173549c160045745a0b80300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000004004000000000000000000000000000000008000000002000000000000000000 [0x15d005173c86f00cfe1240200c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000020000000000044020000000000010000000000000000000000000040000000020000000000000 [0x4c401408c4008fe16802574f50d40301000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000080000000040000000002800010000000001000000000000000000000000000000400000000 [0x5740149cd9009022700235cc40880301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000080000000000100000000000210000000001000000000000000000048000000000000000000 [0x5740149c013e0c4270033244e12c0301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000040000000000000000000000000400000000020000000000000000000400000000 [0x1020051726802574710880300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000040000000000000000000000000400000000000000000008000000001000000000 [0x1020055d2680245c4b0900300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000008000040000000000000000000000001000000000000000000000000000000000000000 [0x15d00517005022700200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000080000000010100000000800010000000000400020040000000000008000000000400000000 [0xf800527268024004b008d7310891f8220140449cf80090035c891f8040080057401] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000080000000000100000002000210000000000000000000000000040040000000000000000000 [0x3640149cc9008f8310025745a1380301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000080000000040000000002000000000000000000000000000000000040000000000400000000 [0x49d02364035744e0880300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000100000000200000000000800010000000010000000000000000000000000000000000000000 [0x57505310034a0d72800300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000080008000040000000000000210000000001000000000000000040000000000000000000000 [0x5740145cc9009023109c00d271680201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000080008000000000000000000000000000000000000040000000040008000000001400000000 [0x5740149c5a009171f84b00c240880201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 6 0x2000000000000080008000050100000002800210000000001400020050020000040048000000001400000000 [0x50245cd72707e12c053104e088030080049d274000235c9c2247e011173e0c90900400c0057405, 0x1000401171f80235c89168033244e12c031c424088030105a004d71f84b00c891382200c030009a, 0x10053e00135c7c009173249c12c04310891382201004000d92700145cc91f003168011c44e08803, 0x45c9c268033107e1f00335c89168033244e12c033e07109022] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000020000000000000100000000000010000000000000000000000000000000000000000000000000 [0x15d00531004f83100200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000100000000200004000100000000000000000000000000000000000000000000000000800000 [0x4a0f20095d414e005c0400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000020000000000010100000000800004000000010000000000020000000000000000000000000000 [0x5740135c01400f8308034c4a01c40301000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000002000000000000000000000000000000000000000000008200000000000000000000000100000000 [0x5740121c014e4810800300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000020000000010200120000100000010000000000000000000000000040000000000000000000000 [0x1310050c3d4023e0c40095d414e01680401000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000020000000010000100000000000000000000000000000000000000000000000000000000800000 [0x430014c4f80095d05c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000020000000010000024000000000210000000000000000000000000040000000000000000000000 [0x1313c8c900d0c31002574f51680300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000020000000010040004000000000200000000000100000000008000000002000000400000000000 [0x5750c008f2324024c4981bc03408490b80301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000020000008000044004000000200000000000001100000000000000000000000000000000000000 [0x15d005023c80245cd5270034c4fe2600301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000020000008000000004000000000200000000000000000000008000040000000000000000000000 [0x4c40145cf23246f0115d1680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000020100000000000004000100800200000000000000000000000000040000000000000000000000 [0x574014a0f200931380c900cd71680201000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000002020000000000004000000000000000000000001100000000000000000010000000000000000000 [0x574014e4fe260034c49c1300300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000002000000000000000000000000000000000020000000000200000000000000010000000000000000 [0x15d2b4024e4811000300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000002000000000000000000000000000000000000010000000010000000000000000000000000000000 [0x4e4a00095d1f00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000002000080000000004000000000000010000000000000000000000000010002000000000000000000 [0x1270055d31002160014e4fe1240301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000004000000000010000020000000000004000000000000000000000000000000000000000000000000 [0x13a0055d430f53080400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000004000000000000210000000000000210000000000000000000000000000000000000000000000000 [0x15d41402324014e9003100300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000004000100000010000020000000000200000000000000000000000000000000000000000000800000 [0x4a0015750c3d4034e8c905c0300c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk23
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk23 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2000200000020000000000000004000000000000000000000000000000000000000000000000000000000000 [0x57401535313c80300800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000000000100000000000000000000000000000000000000000000 [0x15d005452c00200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000100000000000000000000000000200000000000000000000000000000010000000000000000800000 [0x57401354015005805c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000082000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x13f0055d4e40200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000080000000000000000000000000000000000000000000020000000000000000000000000000000000 [0x15d0053f2240200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000080000000000000000000000000000000000000000000000010008000000000000000000000000000 [0x5747c0093f1bc0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000080000000000000000000000000000010001000000000000000000000000000000000000000000000 [0x15d0053f004c42d00200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000100000000000000000000000000000000000000000000000000000000040000000000000000800000 [0x168015754005c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000082000000000000000000000000000010000000000000008040000000000000000000000000000000 [0x574014fc014e487008c41f80201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000100000000000000000000000000000000010000000000028000000000000000000100000000000000 [0x15d004b822402500870e00300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000100000000000010000020000000000004000000000000000000000000000000000000000000000000 [0x1400055d430f53080400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000100000000000000200020000000000000000000010000000000020000000000000000000000800000 [0x15d5010500cf52807105c0400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000100000000000000200000000000000010000000000000000000020000000000000000000000000000 [0x10531002575401c40300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000100000000000000200020000100000000000000000000000000020000000000000000000000000000 [0x105004f50055d500e01c40400c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000100020000000000000000000000000004000000000000000000000000000000000000000000000000 [0x140005310055d3080200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000100000100000000000000000100000000000000000000000000000000000000000000000000000000 [0x57540009283800200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000180000000000000004000000000001004000000000000000000000000000000000100000000000000 [0x575400093f308023f8cc0e00300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000002002000000000000000000000000000000000000000000000000000000050000000000000000000000 [0x51401575390085a1600200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000002000002000000000000000000000000004000000000000020000000008010000000000000000000000 [0x12d0055d514c200c89004631600201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000000000008000040020000000000000000000000000000000000000000000000020000000000000 [0x14545c0240801574f50d40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000004000000000000000010000000000000000000000000000000000000000000000 [0x57401514fe2e00300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000080000000040000000000000010000000001000000000000000000000000000000000000000 [0x15d5140249c01408c42700300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000020000000000004000000000000010000000000100000000000000000000000020000000000000 [0x515310095d310023f8980d40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000002000000000004100000000000000000100000000008000000000000000000100000000000000 [0x15d4b402514f82c0033f8870e00300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000020000000010040000000000000000000000000000000000008000000000000000400000000000 [0x514015750c408034c46f0b80300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000200000000000000000004000000000000000000000000000000000000000000000000000000000000000 [0x15d0054d3f80200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000002002000000000000004020000000000000000000001100000000000000000010000020000000000000 [0x1450055d3d4024e4fe260032704c0d40301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002002000000000000000004000000200200000000000000000000000000000010000020400000000000 [0x15d514024e4d5008f232402130350b80301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002100000000000000000000000000000000000000000000000000000000000000000100000000000000 [0x57545009400e00200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000200000000100000000210100000000800010000000000000000000000000000000000000000000000000 [0x4a001575050094d3e002400d73100301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000200000000100000000000100000100000004000000000000000000000000040000000000000000000000 [0x53528008f830802574e01680300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000200000002000000000000100000000000000000100000000000000000000000000000000000000000200 [0x15d0054d4b4023e0b00240300c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000010000020000000000000000000000000000000000000000000 [0x54401574c42b40300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000200104000000000000000100000100000214000000000000000000000000000000000000000000000000 [0x15d0054d4e802500e0324033e0c43080301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000200004000000000000010020000100000000000000000000000000000000000000000000000000000000 [0x13a0054d400f500d5d3800200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000200000020000000010200104000000000200000000000000000000000000000000000000000000000000 [0x5750c41403535313e0f23240500800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000200000020000000000210020000000000010000000010000000000000000040000000000000000000000 [0x14d4c4025750500900310023d4a01680301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000200004000000000000000020000000000010000000000000000000000000040000000000000000000000 [0x5753a31003534f51680300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000200100000100000000000000000100000014000000000000000000020000000000000000000000000000 [0x5000153528008c40055d380c21c40401000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000200100000000000000000100000000000004000000000000000000000000000000000000000000800000 [0x14d005403e002574c205c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000200100020100000010010024000000800004000000000000000000000000000000000000000000000000 [0x15d50002535313c8034a0d70090c400f53080401000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000000000000000008000008000000000000000000100000000 [0x574015440121c6f0800300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 6 0x2000200104020100000010210124000100800214000000010000000000020000040000000000000000800000 [0x4c401535283c803400c4308033d4a016803010005014d4c4f83c8c901528400d7280040080057404, 0x1680200c004a105005313e002430e0308033d4a0168030110c005313e0024145a00803001280053a, 0x5350c3c8034c4e032403400f8310c20110535c5a00cf52807105c040150c310024c4f83247101105] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000200104000100000000000004000000000200000000000000000000000000000000000000000000800000 [0x15d0054d4a0f200d404e8c905c0400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000200180002000000000000000000000200004011000000000000000000000000000000000000000000000 [0x14d0053f4b402575402e003354c22d00301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000000100010000000200000000000000000000000000000000 [0x5740128001544b02040300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000000000001000000000000000040000000000000000000000 [0x15d0049c005511680200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000004000100000000000000000000000000000000000000000000 [0x574c2009512c00200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2002000000020080000000004000000000200210000000000000000000000000050000000000000000000000 [0x4c40149cc9008fe31002544d516858010044c4fe0092732402544d51600300c0057401] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000004000000000200010000000000000000000008000010000000000400000000000 [0xfe31002544d5160035746f0b80300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000004000000000001100000000000200000000000000000000000000000000 [0x15d004e62d002544b02040300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000200000000000000000020000000000000000000100000000000000 [0x5740154401354890e00300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000004000000010000000010000000040008000000000000000000000000000 [0x544a0008c41f802574e61bc0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000020000000010000020000000000010000000000000000000000000040010000020000000000000 [0x13100551430c400d5d3d45a00c4c0d40201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000040000000000000000000000000000000000000000050000000020000000000000 [0x15d0045a16002545020d40300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000020000010000040000000000000000000000000000000000000000000000000000000000000000 [0x574014c401545184080300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2002000080000000000000000000004000000000001000010000000000000000000000000000000000000000 [0x574014fc01544b4008e62800201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2002000002000000000000000000004000000000000000000000000000000000000000010000000000000000 [0x54401574e6009391000200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000002000000000000000000000000000010000000000000000010000000000000000000000100000000 [0x15d005514e4023107c0800300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000002000000008000000000000000200210000000001000000000000000000000000000400000000000 [0x15d005393540245cc9009513109c0b80401000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002000080000000010000000100000000000004001000000000000000000008000000000100000000000200 [0x575180093f3e0c200cb418c02544380240301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000080000000000000000000004000000010001100000000008000000000000000000000000000000000 [0x574014fce6008c42d002544b021c0301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002002000000000018000040000000000000000000000000000000000008000010000000020000000000000 [0x145460025746f0091716002545020d40301000] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk24
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk24 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x20000000000000000080000004000004000000000000000010000800000000000000000000000000000000000 [0x161004e62800246cfe23c0300c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000004000000000000000000100000000008000000000000000000000000000000000 [0x3f801584b021c0300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000000000000000000100000000000000000000000000000000000000000000 [0x1612c00200400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2004002000000000000000000100000000000000000000000000000000000000000000000000000000800000 [0x1453e0025755205c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2002200000000000000000000100000000000004001100000000000000000000010000000000000000000000 [0x15d30802534f82c003544b41600300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002002100000000010000000000000000000000000000000000008000000008010000000000000000000000 [0x57545460035454021c631600500800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x2002002002000000000010000004000000000200000000000000000000000000000010000000000000000000 [0x57401544014e50c3c803514c91300301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2004000100000000000000004000000000200000001000000000000000000000010000000100000000800000 [0x1520055d500023f8d50e0032d05805c0301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2006000000000000000000004000000000200004000000000000000000000000010000000000000000000200 [0x57401548fe0095116002354c20240301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2004200000000000000000000000000000000000001000000000000000000000000000000000000000000000 [0x575520094d2d00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x5840100400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000004000000000000000000000000000000000000000000000000000000000 [0x1613980200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000000000000000011000000000000000000000000000000000001000000000 [0x161004b4004b80900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000000000000000001000010000000000000000000000000000000000000000 [0x584012d0012800100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000000000000000011000000000000000000000000000000000001100000000 [0x584012e024008b40800200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000020000001000000000000000000004000000040000000000000000000000 [0x3a4cc0087a005611680200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000004000000000000000000000000000000008000000000000000400000000 [0x584e6008630880200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000000000024000001000000000000000000000000000040000000000000000000000 [0xe9398cc00d611680200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x20000000000000000008000040000000000000000000000000000000004000000000000000000000000000000 [0x16100517005021e80200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000008000000000000000000000100010000008000000000000000000000000000000000 [0x584012800142cb021c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000040000004000000000000000000000000000000000000000000000000000000000 [0x102005613980200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000004000004000000000000000000000008000000000000000000000000000000000 [0x584e6008fe21c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000000400100000000000000000000000000000000000008000000000000000400000000 [0x58401418f8008630880200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000008400000000000000000000000000000000000000000000000000000000400000000 [0x1610050b005060880200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000008000000004000000000000000010000000000000000000000000000000000000000 [0x1610050b004e62800200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000000010000100000000000000000000000000800000000000000000000000000000000000 [0x5850c008f823c0200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x20000000000000000080000000000000000000000000000000000000000000000000000000000000000000000 [0x5840146c0100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000000010000000000000000000000000000000000000004000000000000000000000000000000 [0x118005611e80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000008000040000020000000000000000011000000000000000000000000000000000000000 [0x161005022800245ce92700300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000010000000000004000000000000000000000000004000000000008000000000000000200 [0x16100518398021e84b0240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000000080000000000000002000000000000010000000040000000000000000000001100000000 [0x5847e008240051b364a00800400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000080000000000000000000000000000000000800000000000000000000000000000000000 [0x1610051b23c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000080000000040000002000000001000000001000040000000000000000000000000000000 [0x584013d8900091b364b41f80400c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x20000000000002000008000040000000000000000000000001000000004000000000000000000000000000200 [0x12d0051700502270025847a0240301000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x20000000000000180000000000000004000000000000000000000000000000000000000000000000000000000 [0x58528009273980200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x20000000000000080000000000000020000000004000000010000000004000000000000000000000000000200 [0x127005613a402280013087a0240301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000000080000400000000000000000000000010000000000000000000000000000000000000000 [0x1610051b005062800200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000080000040040000000000000000000000000000000000000000000000000000000000000 [0x1610051b005023d80200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000000080008000000004000000000000000000000000000000000000000000000000400000000 [0x5840142ce60091b0880200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000000100000000000000000000001000000000000000000010000000000000000000000000000000 [0x1614a0cc1f00400400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000100000000000000000000000000000000001000000010000000000000000000000000000200 [0x4a001270015847c0240300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000100018000040000000000000000000000000000000000000000000008000000000000000000 [0x161005284610200d1712c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x20000000000002000000000000000004000000000000000000000000014000000040000000000000000000200 [0x4b4e60087c1e8025845a0240300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000002000000000000000000000000000000000000000000000000000000000000000000000000000 [0x584014b40100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000000180000000040000020000000000000000011000000000000000000000000000000000000000 [0x49c014a10228003584e92700300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000002000000000000000000000000000000000010000000004000000000000000000000000000000 [0x1610052d004a01e80200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000002000000008000000004000000000000000010000000000000000000000000000000000000000 [0x5840142c014b4e62800300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000002000000000004000000000000000000100000000000000000000000000000000000000000000 [0x161004fe0052d2c00200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000002000000010000000000000000000000000000000000000000000000000000000000400000000 [0x1610052d0050c0880200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x20000000000200000000000040000000000000000000000011000000000000000000000000000000000000000 [0x58401280014d5022700300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x20000000000002180000000000000004000000000000000000000000004000000000008000000000000000000 [0x1610052d00527398024a07a12c0301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000002000080000000000000000000000000000010000800000000008000000000000000000000000 [0xa00056123c024b51b18c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000002000008008000000000000000000000000010000000010000000040000000000000000000000 [0x1610052d42c0245c7c008a01680201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000002100000000000000000000000004000000000000000000000000000000000000000000000000 [0x1610052d005283080200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000020000000000000040000000000000000000000001000000000000000000000000000000000000 [0x584014c4f62400300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000020000000000000000000000000000000000000001000000000000000000000000000100000000 [0x58531008900800200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000020000080000000000000000000000010000010000000040000000000000000000000000000000 [0x1614c40246ca0008b81f80200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x20000000002000000000000000000020000001000000000010000000000000000000000000000000000000000 [0x4e401584e9008cc2800200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000000200000080000000040000000000000000000000001000000000000000000000000000100000000 [0x584014d40146c013d8900800301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000200000000000400000000000000000010000000001000040000000000000000000000000002000 [0x584014d506240032e07e0340300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000000200000080000440040000002000000000000011000000000000000000000000000000000000000 [0x161005063d80246cd9280034d5022700301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000002000000000000040000000000000000000000011000000000000000000000000000000000000000 [0x58401280014e5022700300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000002000000000000040000000000000000000000000000000040000000000000000000000100002000 [0x139408025847e008200340200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000002000000080000000000000002000000000000011001000000000000000000000000000000000000 [0x161005390051b364a000c9c2400201000] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk25
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk25 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x20000002100000000000000400000000000000000000000000000008000000008000000000000000000000000 [0x51506009615008718c0400800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x20000000100000000080000400000004000000000000100000000008000000000000000000000000400000000 [0x46c01398015854021c03418b00880301000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x20000000004000000010008000000004000000000000000000000000000000000000008000000000000000200 [0x58401460e60093a42c4b0240400c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x20000000004000000000000000000024000001000000000000000000010000000000000000000000000000000 [0x3a4e6009614e8cc1f00400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000002002100000000040000000000000000000000000000000010000000000000000000000000000000 [0x584014e4014b4014a1021f00301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000002002100000000000000000000000004000000011000000004000000000000000000000000000200 [0x161005394a0a000d2d270023087a0240301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x20000000002000180010000040000020000000004000000000000000004000000040008000000000000000000 [0x102005613a40249d18168034e5283087a12c0501000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000004000000000000000000000000000000000000000000000004000000040000000000000000000200 [0x4e8011e8015845a0240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000004000000008008000000000000000000000000010000000004000000000000000000000000000000 [0x1610053a42c0245ca01e80300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000004000000000008000000000000000004000000001000000000000000040000000000000000000200 [0x5853a008c22700242c5a0240300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000004000000010000040000020000001000000000000000000010000000000008000000000000000000 [0x1614e802408cc1f003460e912c0300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x20000000080002000000000004000004000000000000000000000000000000000000000000000000000000000 [0x584013f8014fd2d3980300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000004002100000000040000004000000000000000000000000000000000000000000000000000000200 [0x4b4014a102009614e8e60240400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000004000100010000000000020000000000000000001000000000000000000000000000000000000000 [0x13a0052846002584e92700300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000080000000000000000000000000000000000100000000800000000000000000000000000000000000 [0x2c0015853f23c0300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000100000000000010000000000000000000000100010000800000000000000000000000000000000000 [0x10c004b0280025854023c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000080002000000000400000004000000000000100000000000000000008000000000000000000000000 [0x4fc01585062c0034b4e618c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000100000000080000000000000000000000000100010000000000000000000000000000000400000000 [0x1615000246ca0008b00880200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x20000002000000000000000000000004000000000000000000000800000000008000000000000000000000000 [0x14523c02584e618c0300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x20000000180000000000010004000004000000000000000000000008000000000000000000000000000000000 [0x50001584e60093f430fe21c0400c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000100002000080018000000000000000000000100010000800000000000000000000000000000000000 [0x1615000246d0c008b0280024b50b23c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000100002000000000004000000000000000000000010000008000000000000000000000000000000000 [0x16150002280014b4fe21c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000000180000000000008000100000000000000000100000000000000000000000000000000000000000000 [0x140005614fc0242cf82c00300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000000180002000080000400000004000000000000100000000000000000000000000000000000000000000 [0x5000146c015853f418034b4e62c00301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000000180002000000000000000000000000000000000000000000000000000000000000000000000000000 [0x585400093f4b40200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000002000000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x1615140200400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x20000002000000000080000000000004000000000000000000000000000000000000000000000000000000000 [0x5151b009613980200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000002000000000000010400100000000000000000000000000000000000000000000000000000000000000 [0x16143002515063e00300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000002000000000000010400000000000000000000100010000000000000000000000000000000000000000 [0x5850c00945418b02800400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000002000000000000010400100004000000000000000000000000000000008000000000000000000000000 [0x43001515063e003584e618c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20000002000002000000000000100004000000000000000000000000000000000000000000000000000000000 [0x58401514f80092d3980200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000002000000000080000400000000000000000000100010000000000000000000000000000000400000000 [0x5840146ca000945418b00880400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20000002000002000000000004100000000000000000100000000008000000000000000000000000000000000 [0x584015152d3f8033e0b021c0300c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x20800000000000000000000000000004000000004000000010000000000000000000000000000000000000200 [0x161004e62800256cc20240300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x20002000000200000000000000040000000000000010000001000000000000000000000000000000000000000 [0x161004f62e002545352700300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x20002000000000000000000000000000002000000000000010001000000000000000000000000000100000000 [0x1610055136402280900800300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000002180000000000000404000000000000000000000000000000000000008000000000000000400000000 [0x51401585400093f418fe00c630880201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20000002100000000080000000000000000000000000000000000000000000000000000000000000400000000 [0x161500025151b0880300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 6 0x20000002180002000080018404100004000000000000100010000808000000008000000000000000400000000 [0x2c022008040014042c014b4a00091b3f8f80880400c00585400053f3980242c8718c0300c0051404, 0x23c04418f82c0870111b18c2200c05280013e08f0090b18c0200c004310b0053f46cfe00ce628002, 0x42c01398a00093f4b4fe] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20002000000000000080000000040000000000000000000010000000040000000000000000000000000002000 [0x161005510051b3d8a000c7e0340201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20002000000000000000000400000000000000000011000000000000000000000000000000000000000000000 [0x58506008b8005512d00200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20002000000200000000000000040000000000000000000000000000000000000000000000000000000000000 [0x58401545353d80300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x20040000000000000000000040000000002000000010000000000000000000000000000000000000000000000 [0x16155802408d92e00300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20002000000220000000000400040000000000000001000001000000040000000000000000000000000002000 [0x58401418f6009514d531270042d07e0340301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20002000000200000000000440000000000000000000000000000000000000000000000000000001100000000 [0x161005514d40241824009020800201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20040000000000000000000000000000002000000000000010000000000000000000000000000001100000000 [0x1615580209001364a00800300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20040000000200000000000400000000000000000000000000000000000000000000000000000000000000000 [0x58556009354180200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20040000000000000000000400040000000000000000000000000000000000000000000000000000000000000 [0x58401559063d80300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20042000000000000000000400000000000000000010000001000000000000000000000000000000100000000 [0x106004b80055127002585560800301000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 7 0x228060020860220a0018000054104020102001214010104001001108254028000200000012000421000802200 [0x54517004fe3e0f200d253648c00d27460900b80401117005253f8f224004008005440156c0458412, 0x112500517004c22e00d00c03001270052d3c8013f8c22400345c5d0f403494e02a8240340501000, 0x494fe00927460900b804364b82a88c034050100045d1700539495023e004460c22e0033642903403, 0x56c0257539494fe00cc22300249d182405d0b805408f83c83d0a405380d92e0aa0900d0180540801, 0x49d002a8034fcfe100032308103409010040011754527009173e0c900cf2230023f8871000301000, 0x4e9514fd0000d313f8f83c89c21c062c07e1003d01127324aa09004230810a40d02405015514c402, 0x30802380aa27090011313e0871bc0401000549524610200d3945cf81bc043087a0340300c004b403, 0x2c0871bc2e0113f2a83d03404014e0005312708700d172c07a1bc043e03d03403010004615100539, 0x3f87c1000301145005252404000c02001520055100d5b4e517009514c5023e09c014e0308901e804, 0x460900b8040100045d452400249cf81c403494d921c4001003001524940151517008f2330c924004, 0x24003514d923003494f833071010fe21c7c1000449cc90b817010053f8cc0088c005253644000d27, 0x494cc0087e004b81740245ce92c029010043a4cc008b01f8022e05d00803001390053f01131460f2, 0xd523a4cc05c042a87e0f40d010040013949401549173a403310b81e8033087e0f40d0100400127, 0x5c041003d0a40d01005460c2008b82c07e00c5d0f402549173a42905c0501000494b0004c42e05d, 0x925380aa240041bc5d1000300c0054803545523a4cc00d002c0aa1f804460c42e05d011173087a, 0x45ce00047c1e8023306f174031f8400f40d010041f8013805d0087a1000d00c03000f200545514c2, 0x3087e1f0043c8c92a86f0105d1003d00d253807a0900d01405330013f8aa00925240400340400c00, 0x45ce03246f05c05010004009c0052d3247c00d172c03d00c811f81700c04001250091833090008fe, 0x330c900d2d3809c2300445cb021c7c010811e86f05c043647e0f40d010052708c008871f0020f401, 0x8871f04000d52408c40f42e01404000e04e4013a4cc008e01f8024085d0b803010004fc02514f8, 0x45d393c89c21c04549023107c1e8053a4cc1c45d011271bc2e05c041f8400f40d010053c8013a4cc, 0x10003494c42402e010d923081034090140549c01408c42e00349440008d92040d02404010004b401, 0x3a4e9330022e0b01f8033245d0b824010d92300900c040013f0153949d0233003400b82a8034fcfe, 0x310b8004b02a87e0f4040b824008d92300900c04000cc2e08c1f0034b42e008d91f83d0340400c00, 0x2307c008b01f83d00d52090023647105c0301000240b00052d2300232417008d91c4240340401000, 0x3a4810a41701405001255488c0092d2c0aa0f404324b817424010d91f82e05c041f0710340901005, 0x47e004b02046f00c71090020100024001409270053f3089c00cb82c07e1f0044b4c91743d01152, 0x1f82e05c04014003e13f21c024b4fe1f8032c0811bc40010e9324aa09004380c21c40d0240501487, 0x2700138071008871bc5d1000400c0054801401523a4024b4e02a88c010b81f07a00c901744000cd9, 0x21c2e00cd91f8400f40d01405000e93808c0089c21c02174400f4031bc2e05c033247c1c40901005, 0x2708700c7e1003d00cd90b82400cb02047a0a40901405000cc4fcf20092d3808c00cb81f07a00d27, 0x240c90052d3c88c00cb021c6f00d27204400a417014e0364710900d01405000c4380b82a88c0113f, 0x1bc2e05c05548811e82903409018062300121c7c009522c07e0f4041c424008d92046f05c0401400, 0x4b4f22a89c230054fcfe308871f0052c07e1003d010e0364b81c45d0900649cc9] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x20800000000000180000000040000000000001000000000000000000000000000000000000000000000000000 [0x1610055b4a00249d023300300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20800000000000080000008000000004000000000000000010000000004000000000000000000000000000000 [0x1610055b0052742ce600ca01e80201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20800000000000000000000000000020000000000000000000000000000000000040000000000000000000000 [0x584e90095b1680200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x20800000000000100008000000000000000000004000000000000000010000000000000000000000000000000 [0x1610055b4a00245cc21f00300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x20800000006000000000008000000000000001000000000000000000000000000000008000000000000000200 [0x15b4e402584cc0093a42c4b0240400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x20800000000002000010000000000004000000000000000000000000004000000000000000000000000000000 [0x584014b401460e60095b1e80201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 6 0x20800000006002180018008040000024000001004000000011000000014000000040008000000000000000200 [0x4a11800902270024e5173087a010a01680201128408024e5173087a011181680200c004b4014e805, 0x1e8030115b0052d42c0245ca00080300161005184b40145c013a4e62700349d0b168090100400128, 0x42c5a024040100045ce9398024b4cc1f0035845a0240300c004e50b004cc2800256d2d2700345c7c, 0x42c02584e93989c01127408cc1f0042805a0095b3087a12c09014055840156d020092d398cc00d27, 0x12d] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000000000010000020000000000000000000000001000000000 [0x28089009650900200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000000000000001000040000000000000000000001000000000 [0x900047e005650900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000000000000000800000000000000000002000000000000000 [0x1650048f0f40200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000000000010000000000000000000000000000000000000000 [0x1652800200400] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000010000000100020000000000000000000000000000000000 [0x59498008b82240200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000010000000000000000000000000000000000000100000000 [0x594012e0010800100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000000000010000000100800000000000000000002000001000000000 [0x1652600223c3d008b80900200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk26
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk26 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x200000000002000000000000400000000000000000010000000000000040000000000000000000000100000000 [0x59401418012e07e009390800201000] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x200000000000002000000000400000000000000000000000000100000000000000000000000000000000000000 [0x594014b5062600300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000400000000000000000000000000000020000000000000000010000000000000000 [0x16500489005061000200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000004000000000000000000000000100000000000000000000002000000000000000 [0x3f801594980f40300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000002000000001000000000000040000000000000000000001000002000 [0x2d07e00965364240340400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000002000000000000010000000000000000000000000000001000002000 [0xa000565364240340400800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000001000010000000000820000000000000000000000000000000000 [0x594cc0088f004b82240200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000040000002000000010000000000000000000000000000000000001000000000 [0x594013d801364b80900300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000010000000000001000000000000000000000000000000000000000000000000000 [0x165005003300200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000010000000000000000010000000100020000000000000000002000000000000000 [0x1002e00259498008890f40200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000010000000000001000000000000000800000000000000000010000001000000000 [0x1653300223c40009000900200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000000000080000040000000002000000001000001000000000000000000000000000001000000000 [0x594b4009022700246cd90900300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000400040000000000000001000000000000000000000000000000000001000000000 [0x3d801594b4009060900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000400000000000000000000000000000800000000000000000000000001000000000 [0x1650048f005060900200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000000000010000000000000000000000010000000000000000000008000000000100000000000200 [0xb8005654606300c380240200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000002000000000000000000000001000000000000000800000000000000000010000000000000000 [0x1654b4cc00c8f1000200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000002000000000000000000000000000010000000000800000000000000000000000000000000000 [0x5952d008b823c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000002000000000000000000000201000001000000000000000000008000000000000000000000200 [0x1654b4cc00cd52d0630240400800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x200000000000200000000000004000000000000000000000000000000000000000000000000000000000000000 [0x595353f80300400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000020000000000040040000000000000000000000001000040000000000000000000001000000000 [0x102004f6240025947e009310900201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000020000000000000040000000000000001000000000000040000000000000000000000000000000 [0x1313d802594b41f80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000002000000000410000000000001000000000000000800000000000000000000000001000000000 [0x594cc0088f0052d419000900400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000020000000000040000000000000000001000000000000000000000000000000000000000000000 [0x16500502005312d00200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000020000080000400000000000000000000000010000000040000000000000000000000000002000 [0x1310051b00506280025947e0340301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000020000000000440000000000000000000000000001000000000000000000000000000000002000 [0x59401418014c502008900340201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000200000000000000000000000001000000000000100020000000000000000000000000000000000 [0x4d401594cc260032240100c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200000000002000000000000000000000000000000000000010100020000000000000000000000000000000000 [0x165260024e4a02240300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000220000000000000000000002000000000000001000000040000000000000000000001000002000 [0x1354c4022707e00965364240340400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000000200000000000040000000000000000000000000000000000000000000000000000000000000000 [0x165005354080200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000002000000000000000000000000000000000000000000000000000000000000000000001000000000 [0x139005650900200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000002000000000000010000000000001000000000000000000000000000000000000000000000000000 [0x16500539005003300200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000002000000000000000040000000000000000000000000000000000000000000000000001100000000 [0x4e40159424008f60800200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000002000000000000400000000000000000000000010000000000000000000000010000000000000000 [0x16500539418a01000400800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x200000200000000000000000004000000000200000001000000000020000000000000000000100000000000000 [0x165534fe2d004354890e00300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x200000000100000000000000000000000000000000010000000000028000000000000000000000000000000200 [0x165004b822402500870240300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200000000002002000000000010000000000000000000000000000000000000000000000010000000000000000 [0x594014b500009391000200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000002000000000000410000000000001000010000000000800000000000000000010000000000000000 [0x16533002400b8009394188f1000400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000002000000000000400000000000001000000000000000000000000000000000002000001000000000 [0x4e401330015943d009060900201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000002000000080000400000000000000000001000010000000000000000000000000000000000000000 [0x1650051b2d0024e5062800300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000000080000000000000000000000000001004001000000000000000000000010000000100000000800200 [0x13f004cc30802594b416017010380240201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000002200000000000010000000000000000010000010100020000000000000000000000000000000000 [0xb8005654d49800d39400a02240400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000080000000010000000000000000001000001000000000000000000008010000000000000000000000 [0x4fd18008cc005652d0631600400c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200000002000002000000000000000000000000000000100000000008000000008010000000000000000000000 [0x1454b4b000d6521c631600400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000180000000000000004000000000000000000000000000008000000000000000000000000000000000 [0x165500024fcfe21c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000000100000000010000000000000000201000000100000000008000000000000000000000000000800000 [0x14046002354b021c03594cc05c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000000180002000000000000000000000000000000100000000000000000000000000000000000000800000 [0x140005654b4b000d3f05c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000002100000000000000000100000000001000000000000000020000000000000000000000000000000000 [0x5140150001594cc008f82240201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000002000002000000000000000000000000000010000000000000000000000000000000000000000000000 [0x5952d009452e00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000200000000000000000004000000000000000000000000100000000000000000000000000001000000000 [0xfe260025954d0900300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x200000200002000000000000400000000000001000000000010000000000000000000000002000000000000000 [0x535390096533002418a00f40300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200000200000200000000000000000000000000000000000000100000000000000000000000000001000000000 [0x135260025954d0900300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000200000000000000000400000000000000000000000010000020000000000000000002000000000000000 [0x1650054d41802280890f40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000200000000000000000014000000000000000000000000000820000000000000000012000001000000000 [0x1653f8022240123c400f403535000900301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000200000000000010000000000000000000004000000000000020000000008000000000100000000800200 [0x11830802534890096518c1700c380240201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200000200000202000000000004000000000000000000000000100000000000000000000000000000000000000 [0x4d4015954d4b4fe2600500800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000200000200000000000410000000000000000010000000000800000000000000000010000000000000000 [0x1654d402535002e0034188f1000300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000200002000000000000014000000000000000000000000000020000000000000000000000000000000000 [0x594fe0094d4e5002240400800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200002000000000000080000000000000002000000011000000000000040000000000000000000000000000000 [0x59401544b80091b364b41f80400c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000202000000000000000000000000000001000001100000000000000000000000000000100000000000000 [0x534b400965514b000ccc0e00200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200000200080000000000000004000000000000000000100000000000000000000000000000100000000000200 [0x4fcfe00965534b000c380240200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200000202080000000000000000000000000000000000100000000000000000000000000000000000000000000 [0x534014fc01595452c00300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200002000000200000000000400000000000000000010000001000000000000000000000000000000000000000 [0x59401418012e001545352700301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200002000000020000000000400000000000000000000000000001000000000000000000000000001000000000 [0x165544024c490009060900200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200002000002000000000000000040000002000000001000011000000000000000000000000000000000000000 [0x3d8012d001594d928003545392700301000] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk27
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk27 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x5a40100400] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x200040000002000000000000000000000000000000000000000001000000000000000000000000000000000000 [0x16500539005562400200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x200004000080000000000000000100000000000000001000000000008000000008000000000000000000800000 [0x1520053f3e08700d652d06305c0400c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200004000000000000000000000000000000000000000100000000020000000008000000000000000000000000 [0xb0224025955218c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200002002100000000010000000100000000000000001000000000020000000008000000000000000000800000 [0x5140150118008f822402595512d06305c0501000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200002002100000000010000000000000000000000011100000000028000000000000000000000000000000000 [0x50118009452d0022e08900965544b021c0401000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x200002002100000000000000000000000000000000000000000000008000000000000000000100000000000000 [0x5954500951500870e00400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200002202000000000010000000000000000000000010100000000000000000000010000000000000000800000 [0x14d00518005452e0b000d655445805c0401000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200004000000000000010000000000000000001000010000000000000000000000000000000000000000000000 [0x165548cc00d182e00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200004000000000000000000000000000000200000000100000000028000000000000000000000000000000000 [0x5488900965354b021c0400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200004000000002000010000000100000000001004000100000000000000000000000000000000000000000200 [0x12d0055246002594cc308033e0b00240301000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x200004002000000000000000000000000000001000000000000000000000000000000000000100000000800000 [0x5143800965548cc05c0400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200004000100000000000000000000000000001000000000000000000000000008000000000000000000800000 [0x50001595523306305c0500800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200004000100000000000000000000000000000000001000000000000000000008000000000000000000800000 [0x15200540005652d06305c0400c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200004000100000000010000000100000000000000010000000000020000000000000000000000000000000000 [0x5955246003500f8008b82240200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x200040000000000000000000040040000000000000010000000000000040000000000000000000000000002000 [0x59401559023d8032e07e0340300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200040000000000000000000000040000000000000000000000000000000000000000000000000000000002000 [0x3d801595560340300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200040000002000000000000000000000000000000000000000000000040000000000000000000000000000000 [0x4e401595561f80300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x202004002000000000000000000100000000200004000000000000008000000000000000000100000000000000 [0x1650055d54802514f830803354870e00301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200042000000220000080000000000000002000000001000000000000000000000000000000000000000000000 [0x16555802545354c40346cd92d00300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200040000002200000000000000000000000000000010000010000000000000000000000000000000000002000 [0x5955600939280024d4b80340300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x200040000002000000000000000000000002000000000000001001000040000000000000000000000100002000 [0x13900565364022707e00956240200340401000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x200042000000020000000000000000000000000000000000011001000040000000000000000000000000002000 [0x544a0009312709000d655587e0340400c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x202002000000000000000000000100000000001000010000000000020000000000000000000000000000000000 [0x15d00565544023e0cc008b82240201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x202000200080000000000000004100000000000000000000000000028000000000010000000000000000000000 [0x15d005653f802534f8224034fc871600301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x202002000080000000000000004100000000200000001100000000008000000000010000000100000000000200 [0x594b416003544d521c380240500c58005512c00900c02000fe594b4008b002402008004fc0257401, 0x4fcfe008f82c002594b416003544d521c3802405010f82c002] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x220000000002000000000000400000000000000000001000010001000000000000000000000000000000000000 [0x16100539005652d002418a02400301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x220000000000000000080000400000000000000000000000000000000040000000000000000000000000000000 [0x5940146c01585061f80300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x202004200000002000000000004000000000200000001100000000000000000000000000000000000000000200 [0x548015752d00965534fe2d004354b00240301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x220000000000220000000000040000000000000000001000001000000000000000000000000000000100000000 [0x165584024d5314089c010b40800200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x220002000000020000000000000000000002000000010000000000000000000000000000000000000000000000 [0x165005614c402544d92e00300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x220000000002000000080000400000000000000000000000000000000000000000000000000000001100000000 [0x165584024e401418240091b0800201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x220040000000000000000000040000000002000000000000000000000000000000000000000000000100002000 [0x595610095640802364200340300c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000010000000000020000000000000000010000000000000000 [0x2e089009691000200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000010000000000000000000000010000000000800000 [0x5a4012804005c0300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000008210008000000000010000000000800000 [0x5a40121c7c008811bc4005c0400c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000000050000000000000010000000000000000 [0x5a4011f87c1000300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000 [0x16905c0200400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000008040000000000000000000000000000000 [0x87005691f80200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000020000000000000000012000000000000000 [0x5a489008400f40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000000000020000000000000000002000000000000000 [0x169004890f40200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000001000000000000000000000000000000000002000 [0x169270020340100800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000100000000008010000000000000000000000100000000 [0x1692c00221c7c0800300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000020000000008000000000000000000000000000000000 [0x5a4012b40121c0100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000000010000000010000000000000000000000000000000 [0x5a401280011f00100c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000000020010000000000000000000000000000000100000000 [0x169004ad004a00800200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000001100000000008210000000000000000000000000000000 [0x169004b4204022c0871f00300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000001000000000000000000000000000010000000000800000 [0x2d0015a44005c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000010000000000000000000000000000012000000000000000 [0x5a4b8008400f40200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000 [0x169330020900100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000010000000000000000000000000010000000000020000002000 [0x5a4c400858004290340200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000010000011000000000000000000000000000000000000000 [0xb8004a0005692700200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000000010000000000100000000000000000000000000000000000 [0x5a4b82300300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000004000000000000008000000000000000000000000000000000 [0x169004c221c0200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000014000000000000008000000000000040000000000000002000 [0x169004c43080221c4e0340300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000 [0x5a4c42d00300400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000000200000000000100000000000000040010000000400000000000 [0x16932402260011684c0b80300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000800004000000000000000000020000000000000000400000002000 [0xd7005690b802308710340300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000200000000000000400000000020000000000000000000000002000 [0x5a40135401268710340300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000001000010000000000800000000000000000000000000000000000 [0x330015a4b823c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000000000800000000000000000000000000000000000000000020000000000 [0xd7005690a40200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000020000000200000000000000100000000008000040000000000000000000000 [0x5a4013d4d50086f004981680201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000000004000000000000000000000000010000000000000000000000000000000 [0x169398021f00100800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000040000000000000010000001001000000000000000000000000000100000000 [0xb800569270023d8900800300c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk28
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk28 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2000000000000000100000000000000000000800004000000000000000000000000000000000000000000000000 [0x169004d7005283080200c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000008010000000000000000000000000000000000000000000000000000000000000000000 [0x169005174300200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000400000000000001000000000010000800000000000000000000000000000000000 [0x5a401330a00090623c0200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000010000000000001000000000000000000000000000000000002000000000000000 [0x16900500330020f40100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000004000000000200004000100000000008000000000000000000000000000000000 [0x169004fe30802354b021c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000004000000000000000000000000100000000000000000000000000001000000000 [0x169004fe260020900100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000 [0x5a4013e00100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000004100000000000000010000000000008000000000000000000000000000000200 [0x169004fe2e0023e0870240300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000014000000000001000010000000000000000000000000000000000001000000000 [0x169004fe33002400b80900300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000010000000000800000000000000000000000000000000008000000400100000000 [0x1690050035c4b00c2e0800200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000400000000000000000000004000000800000000000000040000000000000002000 [0x1690050623c022a84e0340300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000010000000000000200000000000000000100000000000000008000000000000800000 [0x43001354012304b0096905c0201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000010000000000000000004010000000000800000000000000040000000000000000000 [0x1690050c308b800c8f1380200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000010000000000000000000010000000000000000020000000008000000400000000000 [0x10c004b81c4025a44b0b80300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000010000000000000200000000000000000000000000000040000000000400000000000 [0x43001354015a45a0b80300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000010000020000000000000000000000000000000000000000000000000400000000000 [0x430f5009690b80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000010000000000000200000010000000000000000000000000000000000000100800000 [0x10c2e002354200096905c0200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000008000004000000000200000000000000100000000000000000002000000000000000000 [0x16900517260023f8d51240300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000020000000000000000000200004000004000000100000000000040008000000000000000000 [0x49401354015a4aa168033088c12c0301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000010010004000000000200000000000000000000000000000000000000000000000000000 [0x5a4014610c008fe3540200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000010000000000000000000004011000000000020000000000000000000000000000000000 [0x118004c22d0025a4b82240300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000010000000000000000000000000000000000000000000000040000000000400000000000 [0x1694605a0b80400400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000010010004000000000000200000000001000000000000000000000000000400000000000 [0x118430fe00d693249c0b80400800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000080000400040000000000000000000001001000000000000000000000000000000002000 [0x418f60096946c9c00c900340200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000080000000040000000000000011000001000000000000000000000000000000000000000 [0xf62e0022d0015a51b2700300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000080000440000000002000000000000010000000000000000000000000000000000002000 [0x16946c0241801408a0008d90340201000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000080000000000000000000000200000000000000000000000000000010000020400000000000 [0x5a52732403130350b80300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000020000000400000000000a00000000000000400000000000000000000000000000000000200 [0x16900525418d700c9a004d50240201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000020000000010000000000000000010000000000000000020000000040000000000000800000 [0x125005002e002138015a47105c0301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000020000010000000000000000000010000000000000000000000000000000000400000002000 [0x5a401430014942e008b80340201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000080008000044000000000200000000000001000000000000000000002000020000000000000 [0x12700517005694089c00cfe354490d40401000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000080000000004000000000000000000000000000000000000000040000000000400000000000 [0xfe0056949c5a0b80400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000100000000000000000000000000000000000000000000000000000010000000000000040000 [0x5a4014a04c0480300800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000 [0x5a4014d40100800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000002000000000404000000000000000010000010000800000000000000000000000000000000000 [0x5a4014b506280033f8b823c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000002000000000000100000000000004000000000000000000000000000000000000000000000000 [0x1690052d004f83080200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000002000000000000000000000000000010000000000000000000000000000000000000000000000 [0x12d005692e00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000000100000000000040000000000000000000000000000000000000000000000000020000042000 [0x169005283d81200c290340200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000002000000000000000000000000000010000000000800000000000000000002000000000000000 [0x1692e0024b48f0f40300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000002000000000004000000000000000000000010000020000000000000000010000001000000000 [0xfe0056922402280400092d0900201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000002000000000000100000000201000000000000000008000000000000000000100000000800200 [0x12d004f8005693301700cd521c380240401000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000002000000000004000000000001000010000010000020000000000000000002000000000000000 [0x5a4014b4cc008fe2e002280890f40301000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000020000000000000000000002000000010000000000000040000000000000000000000000002000 [0x5a531008d92e07e0340400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000020000000000000000000000000000001000000001000000000000000000000000000000000000 [0x5a4b4009312400200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000002000010000004000000000001000010000000000020000000008000000000000000000000000 [0x1183f8025a4b8224034b4cc18c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000020000000000000000000000000010000000000000000000000000000000000000400000000000 [0x4c4015a4c40b80300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000020080000000004000000000000000000000000100000000000000000000000000400000000000 [0x4c4fe260035a5270b80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000020000080000000000000000000000000000000000000000000000000000000000001000000000 [0x5a5310091b0900200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000020080008000004004000000000200000000001000000000000000000010000000000000000000 [0x1270056945c023f8f2009313249c1300401000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000004000000000000000010000000000000000000000000000000000000000000000 [0x5a4014d4fe2e00300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000000000000000000000010000010000000000000000000000000000001000000000 [0x5a4014d4a0008b80900200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000000000000000000000000000010000000000000000000000000000000100000000 [0x16900535004a00800200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000000000000000000000000000000001000000000000000000000000000000000000 [0x169005352400200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000000000000000000000000000010100000000000000000000000000000000000000 [0x5a4014d4a02600300800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000000000000000800004010000000000000000000000040048000000000000002000 [0x169004d716802308b812c034d44e0340301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000000000000000800000000000000400000000000000040000000000400100000000 [0x169004d700535268021682e0800301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000000040000000000000000000000000008000000000000000000000020000000000 [0x5a4014d4013d8870a40300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000200020000000000000000000000000000004000000000000000000000000000000000000800000 [0x5a401494aa0093505c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000400000000000001000000000000000020000000000000000012000000000000000 [0x135004cc0056922402418400f40301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000400000000000000000010000000000000000000000000000000000000100002000 [0x5a401418014d4b8008200340201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000200000000000400000000000200000000000000000800000000000040040000000000000800200 [0x1690044e005354188f05c043545a0240301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000200100000000000000000000000000000000000000008000000000000040000000000000000000 [0x4d4015a528008871380200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000200020000000000000000000000000010004000000100000000000040000000000400000000200 [0x135005692e0aa00d250b8022305a0240301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000200100000000000000000000800000000000000000000000000000000010000000020000000000 [0x5a40135c014a04c009350a40201000] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk29
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk29 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2000000200000000000000000000000000000200004000000000000100000000000000048000000400000002000 [0x1690054d354023084b0b8032304e0340301000] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2000000000080000000000000000000000000000000001000000000000040000000000000010000000100000000 [0x13f005691f84000cb40800200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000002000000000000004000000000000000000000000100000000000000000000000000000000000000 [0x5a4014e4fe2600300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000002000000000000000000000000000000000000010000000000000000000000010000000000000000 [0x5a4014e4a01000300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000002000000000000000000000000000000000000000000000210000000000000010000000000000000 [0x5a4014e4810087c1000200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000000202000000000400000000000001000000000000100800000000000000000010000000000000000 [0x5a4014d4014b4cc260034188f1000301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x2000000000000202000000000000000000000000000000000000000000000000000000000000000000000000000 [0x5a4014d4014b40100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000002000000000000000000000000000000000000001000000000000000000000000020000000000000 [0x5a5390089c0d40200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000002000000000000000000000000000010000000000000000000000000010000000000000000000000 [0x5a4c4009391600200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000002000000000000000000000000000000000120000000000000000000000000000000000000000000 [0x5a539008b02b40200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000002000000000000000000000000000010001000000000000000008000000000010000000000000000 [0x5a4c42d0034e46f1000300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000002002000000000400000000000000000000000000000800000000000000000010000000000000000 [0x1690052d005394188f1000400c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000002000000080000400000000000000000000000001001000000000000000000000000000000000000 [0x16946c024e5060089c2400200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000002000000010000004000000000200000000000001000000000000000000010000000000000000000 [0x5a518009393f8d500c9c1300200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000002000080010000040000000000000010000000000000000000008000040002000000000000000000 [0xc40046f00569168024e527461021240501000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000080000000000000000000000000000000000000000000000000000000000000000000000100800000 [0x80015a53f05c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000002200000000000000000000000000000010000000000020000000000000000010000000000000000 [0x135004b8224025a5391000300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000080000000000000000000000000000000000020000000000000000000000000000000000000000000 [0x1694fc022b40100800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000002000000100000000000000000000000000000000000000000000000000000000000000000000002000 [0x5a545009280340200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000082000000000000000000000000000010000100000000000000000000000000000000000100800000 [0x139004b0004c4080025a53f05c0301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000080000000000000000000000000000000001000000000020000000000000000000000000000000000 [0x2d0015a53f2240300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000080000000000000000000000000000000001000000000000240000000000000010000000100000000 [0x4fc015a47e100032d0810800300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000080000000000000400000000000200000010000000000800000000000000000000000000000000000 [0x1060053f354025a4b823c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000002000000000000000000000000000000000000000000000008000000000010000000000020000000000 [0x1695140221c580a40300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000000100000000000000000000000000001000001000000000020000000000000000000000000000800000 [0x50001330012d0015a48905c0301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000002000000000000000000000000000000200000000000000000000000000010000000000000000000000 [0x5a545324031600100800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000002100000000000000000000000000000000010000000000020000000000000000000000000000000000 [0x51401500015a4b82240300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000002000020000000010000020000000000000000000000000000000000000000000000000400000000000 [0x1450050c3d4025a5310b80300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000002000002000000000000000000000000000010000000000008000000000010000000100000000000000 [0x169005454b4022e058008870e00201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000002000200100000000000000000000000000000000000000000000000000000010000000000000000000 [0x5a4014d401515281300300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000000000000000000000000000000000000000000000000040000000000000100002000 [0x1695345a00c200340200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x1695340200400] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000000000000000000001000010000000100000000000000000000010000000000000000 [0xb8004cc260025a54d1000300c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000000000000100000000000210000000000000000000000100000000 [0x169005512c08100c7c0800200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000000200000002000010000004000000000200000000100000000000000000008000000000000000000000000 [0x1183f8025a54d2c0034b4d518c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000000400000000000000000000000000000000000000000000000002000000000000000 [0x5a401535060f40300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000000010000000000001000000000000100000000000000000000000000000000000000 [0x5a40153500008cc2600200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000000004000000000001000000000000100000000000000000000000000001000000000 [0x169004fe3309800d4d0900200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000000010000000000200000000000000000000000020000000008000000000000000000 [0x100005691c402534d512c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000010000000000000000000000000000000900000000000000048000000000000000000 [0x5350c0096923c022304e12c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000000400000000000000000000000000400000000000000000008000000400000802200 [0x9a005695344b00d060b81700c0d0240201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000200000000000000010010000000000800004000000000000000000000000000000000000000000000000 [0x1695340235c01431003080300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000000200080000000000000000000000000000000000000000400000000000000000000000000400000000000 [0x534014fc9a009690b80200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000200002002000000000014000000000000000000000000000000000000000000000000000000000000000 [0x5a5390094d4b5003f80400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000200000200000000000410000000000000000010000000000800000000000000000000000000000000000 [0x5a4015353541803400b823c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000000200002202000000000010000000000000000000000010100000000000000000000010000000000000000 [0x135005000054d4b49800d392804000c044d401400014b4a02600300c005a401] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000000000000000000000008000000000010040000000000000040000 [0x1690055121c021604e0480300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000000200080000000000000000000000000200004010000000000000000000000000000000000000000800200 [0x14d2e0025a53f05c03354c20240300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000000000000000010000000000000000000000000000000000000000 [0x169005512800200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000440000000002000000010000010001000040000000000000000000000000000000 [0x54502009062809000d69364b81f80400c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000004000000000000020000000008010000000000000000000000000800000 [0x151004ad004871f0025a4e605c0301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000000010001000000000000010000000000000000000000000000000 [0x169544b400cc41f00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000000000001000000000000000000000000000010000000000800000 [0x1512d0025a44005c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000000000000800000000000000000000000000000000000000000000000040000 [0x5a551008d70480200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000004000000000001000010000000000008000000000010000000100000000800000 [0xcc005692e0023f8870e0035445805c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000000100000000000004010000000000000000000000000000000000000000000000 [0x5a401544f8008c22e00200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000000000040000000000000000001000001000000000000000000000000000000000002000 [0x5a5514089c010b40340200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000002000000000080000000040000000000000000000000000000000000000000000000000000400000000000 [0x5a55149d020b80500400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000010000040004000000000000000000000000000000000000000000000000400000000000 [0x3c8015a551461020b80500800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000010000000000000000001000000100000000000000000000000000000100000000000000 [0x11800569544b000ccc0e00200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000000000010000040004000000200210000000001000000000000000000012000000000000000000 [0x118408025a4f232403544d53109c0104c1240201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000000020080000000040020000000000200000000000100000000000000000000000000400000000000 [0x102004f5005514c49800d6949cc90b80401000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000020000000000004000000000000000000000000000000000000000010002000000000000000000 [0x1694c40254458008fe1240200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000000200000000000000040000000000000000000000000000000000000000000000000000000002000 [0x5a401544f6009350340200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk30
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk30 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2000040000000200000080000000040000000000000010000000000000040000000000000000000000000000000 [0x4d4015591b3d8035a4b81f80300c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2000004000000000000000000000000000000800014000000000000000000000000000000000000000000002000 [0x5a4015480135cc4008c20340201000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000002002002000080000000000000000000000000000000001100000000008000000000000000000000000000 [0x5140149c015a551270034e4981bc0301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000002000080000000000000000000000000000000000020010000000040000000000000000000000000000000 [0x1694fc02544a0008ad1f80200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000002000002020000000000040000000000000000000000001000000000000000000000000000000000000000 [0x4e4015a5514c5022700500800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000002000000000000000000004000000000001000010000000000008000000000010000000100000000 [0x5a5512d0034e4a0100033986f0800300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks181 5 0x2000002000002000000000000000000000000000000001000010000000040000000000000000000000100000000 [0x544015a4b41f8034e4a00800300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000002200000000000000000000000000000001000011000000000000000000000000000000100000000 [0x1692d00254535270034e4a00800300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000002002000000000000000000000000000000010000000000000000000000000010010000000000000000000 [0x14500569544c400c581300200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002000080000000000000000000000000000010000000000000008000000000000000000000000000000000 [0x169310025453f21c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002002000000000008000044000000000200200000000000000000000000000010000000020000000000000 [0x5450200969514c900d17160023f8d50d40301000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000002202000002000000000000000000000000000001000000000000000000000000000000000000000000000 [0x5454d4b4035a5452d00300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000002002080002000000000004000000000200000010000000000000000000000010000000000000000000000 [0x5a5450093f4b4fe00d51354b81600400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000002002080000000000000000000000000000000000000000000000000000000010000000000000000040000 [0x145005695453f00c580480200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000002200000000000000000000000000000001000011000000000000000000000000000000100000000800000 [0x53401330012e03800969544b405c0401000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000004000000000000000000000000000000000000000000000000008000000000000040000000000000002000 [0x5a4015480121c4e0340300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000004000000000000000000000000000000000000000000000000000000000000000000000000020000040000 [0x54829009690480200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000004000000000000000000000000000000000004001000000000020000000000000000000100000000000000 [0x169004c22d002548890e00300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000006000000000100000000000000000000000010000000000000000000000000000010000000000000002000 [0x15200569544c400c4c005280340201000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000004000080000100000000000000000000000000000000000000000000000000000000000000000000000000 [0x5493f009694a00200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000004000000002000010000000000000000000000000000000000000000000008000000000100000000800000 [0x12d00569460020e0015486305c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000004000000000100000000000000000000000000000000000000008000000000000040000000000000000000 [0x548015a528008871380200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000004000000002000010000004000000000200000000000000000020000000000000000000000000000800000 [0x169460024b4fe354035488905c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000004200080000000000000004000000000001000000000000000000000000000000000000000000000000000 [0x14d005694fc02548fe3300300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000004002000000100000000000040000000000000000000000000000000000000000000000000000000000000 [0x5a40154801515283d80300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000006000000000000010000000000000000200000001000000000000000000008000000000100000000000000 [0x152460025a4b418c03544d50e00300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000040000000000000080000000000000000000000000000010000000000000000000000000000001000000000 [0x5a556008a00051b0900200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000040000000000000000000000000000000000000010000000000000000000000000000000000000000000000 [0x156005692e00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000006002080000000000000000000000000000004000000000000008000000000010000000000000000000000 [0x5a40154801514c2009514fc871600401000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000040000000000000080000000000000000000000000000000000000040000000000000000000001000000000 [0x1695587e00d1b0900200800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000040000000020000000000000000000000000000001000000000000000000000000000000000000000002000 [0x1694c402558b40340300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000040000000000000080000000000000000000000001000000000000040000000000000000000000100000000 [0x5a47e0095646cb40800400800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000040000000200000000000400000000002000000001000000000000000000000000000000000000000000000 [0x15600535418025a4d92d00300c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2000800000080000000000000010000000000000000000000000000100000020000000008000000000100800200 [0x56d000088c12c025a53f05c031c4200240301000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2000800000000000100000000000040000000000004000000000000008000000000000000000000000000000000 [0x1690055b4a0023d8c221c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000800000000000000000000000000000000000004000000000000000000000000000000000000000000000000 [0x1690055b3080200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000040000002000000000000000000000000000000000000001000000000000000000000000000000000000000 [0x558015a5392700300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000040000000200000080000400000000000000000000000000000000000000000000000000000000000000000 [0x1695591b00d354180200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000042000000000000080000000000000000000000011000000001000000000000000000000000000100000000 [0x1512e0025a51b2d003558900800300c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000800000000000000000000400000000000000004000000000000800000000000000000000000000000000000 [0x1690055b418c223c0400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000800000000000000000000000000000000000004010000000000800000000000000000000000000100000000 [0x5a4b823c0356cc20800300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000800000000000020000000000000000000200004000004000000000000000000000000000000000100000000 [0x1690055b005252a802354c20800301000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2000800000000200000000000400000000000000000000004000400000000020000000040000000400000800000 [0x56c012a89a00871138024d5060b8170100456d060089a005351380200c005a401] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000800000000200000000000000000000000000000000000000400100000000000040008000000400000800000 [0x9a0055b168025a48c12c034d42e05c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000800000000200000000000000000000000000000000000000000000000000000000050000000000000000000 [0x5a4014d40156c4e1300300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000800000000200000000000000000000000000004010004000000000000000000000040000000400000002000 [0x169005352e0023082e0095b2a84e0340401000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2000800000080000000000000000000000000000000000000000000000000000000000010000000000000040000 [0x5a40156d3f0084c0480200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000800000080000000000000000000000000000000000000000000000000000000000000000000000000000000 [0x1690055b4fc0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000800000080000000000000000040000000000010000000000000000000000000010000000000000000000000 [0x169004f63100256d3f1600300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2000802000000000100000000000000000000000000000000000000000000000000000000000000020000002000 [0x151005694a00256c290340300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000800200000200000000000010000000000000000000004000000000000020000000008000000000100000000 [0x4d40156caa0094d4004b00c710800201135005000055b0800200c005a401] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000800000080200000000000000000000000800004000000000000000000000000000040000000000000002000 [0x5a40135c0156d3f308034d44e0340301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000800000080000000000010000000000000000000000000000000000000000000000000000000400100000000 [0x1690055b4fd0c00c2e0800200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000800200000000000000000000000000000000000010000000400000000000000000000000000400000802000 [0x56c01534015a42e05c032e09a0340301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 6 0x2000800200080200020000010410000000000a00004010004000400900000020000040048000000400100802200 [0x35c043549a0090c1380256cc20800d02405011250055b4310000cd5308200240400c004d4015a405, 0x2e0025350c138033545a080034fcc22688f05c050114d354024d49a05c030080056c014952541900, 0x35c4b0085a0b82000c020009a0050c56d3f35c032688c0088f0b81700cc21c420024040100053535, 0x471138024d42e05c033545a08009010040010035c5a008d512c024d48f0b817010710800d00c04, 0x354b82680356d3f35caa168052304e12c034d50623c2e05c05308710800d024050148c] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000800200080000000000000000000000000000000000004000000100000000000000000000000000100000200 [0x534014fc015a4aa2300356c200240301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000802000000000000000000000000000000000004000000000000008000000000000000000000000000000000 [0x56c015a551008c221c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 6 0x2000806002080200100000000000040000000800014000000000000008000000000010050000000020000042000 [0x5454d4d7008f63080256c581300321c4e034030115b0053535c02308871300300c00548015a404, 0x1301200c040015254801544c40093535c58048044fc8703403011520055121c024d412008030015b, 0x1604e13012010870a40d00c054a0013d829009351381200c030013f56c015453535c033088700928, 0x1514d40256d2835c033d8c430803] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000802002000200100000000000000000000000000000000000000000000000000000000000000000000000000 [0x15b005514d4025a5454a00300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2000802000000200000000000000040000000000004000000000000000000000000000040000000000000042000 [0x1695440256cc2008f6048024d44e0340301000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2000804000000200000000000000000000000000000000000000000000000000000000000000000000000000000 [0x5a40156c01548014d40101000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000000000000000000000050000000000000000000000000800000 [0x15d1f0025a47e05c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000000000000000000000000000000000000000000000000800000 [0x1690055d05c0200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000000000000010000008000000000000000000000000000000000 [0x5a401574012800121c0101000] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181Chunks.Chunk31
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source181Chunk31 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x2020002000000000000000000040000000000000000000000000000000000000000000000000000000100000000 [0x584015a551009020800200c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2002000002000000000000010000020000000200200000000001000000000000000000000000000000000000000 [0x15d5150c00cf5354025a4c92700300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000008010000020000000000000000000001000000000000000000000000000000000000000 [0x1690055d00517430f52700400c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000010001000000000000200000000000000000000000100000000 [0x1690055d310022d0810800300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000000001000000000000200008000000000000000000000000000 [0x574015a4b4008811bc0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000000001000000000000000000000000000000000000000000000 [0x15d005692d00200800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000010000020000000008000008000000000000000000000000000 [0x1690055d310ad00c871bc0200c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000004000000000000000000000000000000000000000010000000100800000 [0x15d004e6080025a44005c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000201004000100000000008000000000000000000000000000000000 [0x5a401574cc30803354b021c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000008000000004000000000200000000001000000000000000000000000020400000000000 [0x15d0056945cf232404270350b80300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2002000000000000080008000000004000000200000000000000000000000000000040000000000000000000000 [0x574015a5173c80349cd51680300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000000000080000000000000000000200210000000001000000000008000000000000000400000000000 [0x1690055d004d53109c00d273246f0b80401000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000010000000020000000000010000000000000000000000000050000000000000000000000 [0x5a40157518310033d45a1600300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000000080000000040004000000000000000000000000000000000000000002000020000000000000 [0x574015a4f200927408490d40400c00] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000100002000000000000000000000000004011000000000000000000008000000000000000000000000 [0x1404b402574c22e0035a4b418c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000000000020000000010000024000000000000000000000100000000008000000002000000000000000000 [0x15d0050c3d4f200d312606f00c490040443001574981bc031240100c005a401] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000002000000000000000000004000000000000000000000000000000000000000010000000000000000000 [0x574015a4f2009451300200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2002002000080000000000000000000000000000000001100000000008000000000000000000000000000800000 [0x574014fc012c08700969544b405c0401000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2002002000000000000000000000000000000000000001100000000008010008000000000000000000100000000 [0x15d00569544b400cb01f00221c6f0800301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2002000200100000000000000000000000000001004001000000000000000000000000000000000000000000000 [0x1695340250001574cc008c22d00201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002000200100000000000000000000000000000000000000000000000000000000000000000000000000800200 [0x1695340257417009400240200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002000200100000000000000000100000000200004000000000000008000000008000000000100000000000000 [0x534013e0c20096918c02500d521c3801004534f80096918c02354870e00300c0057401] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2002002000000000000000000000000000000001004011100000000008000000008000000000000000000000000 [0x574cc008c22d0025a4b82c0035448718c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002002000000000000000000000000000000000200000000000000000000008000000000000020000000000000 [0x5a401574013246f009510d40201000] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2002002000002000000000000000000000000000010000000000000000000008000000000000000000000000000 [0x5a55131003575391bc0300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2002004000000000000000000000000000000001000000000000000008000000000000000000000000000000000 [0x5a401575523300321c0100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2002002002000000000010000004000000000200000000000000000000000000000010000000000000000000000 [0x5a40157401515183f803544d51600301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 6 0x2002002000082000000000000000000004000000010001120010000008250008000000000010000000100800000 [0x54487009692c07e100042d08108003010005755d00539280022c0ad1f8032d08108003010004fc03, 0x280022c0ad1f80321c7c080032046f100170100539801310012c07c008b41f81700c040013928001, 0x5a551310b4010e6] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 6 0x2002002002002020080018010044024000000200210000000001100000000008000050012000020400000000000 [0x130490080445c014c4fe3c803270581300300c0049cfe005173c8c900c4c1240200c005440257406, 0x1242e0100431098009513545800d271242e00c03000f2005453f8015a5313c8c9011173549c16004, 0x100049cfe004f5005173c8c91bc04130490080400151544c4009392606f00cf53549c1600449d02, 0x5024c4c91bc0345cf5354580109c1303500c03001184c40145cf53c8033f8c4260032705813003, 0x130490d42e010053d4d5008c9005172606f00c5a1604c00c043d40145cc91bc031604c00803000fe, 0x5a5313c8c90110c3f8c4270044e5172606f010f53545a16004] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 7 0x2002042202104022120000010610164000100800214000000011100908044028008050048012000000100802000 [0x501404b50c3d8044190035ca00115d494e02607a1bc0621c58138033e0c20f42003405014005a40f, 0x10054a12500900310c21f8043d45a1000300c004c54d3c80231098008f51f84b1000400c0051402, 0x168034a0c20f40d01004001310093a494f2009283d4a000d00310c21f8042608c168035344e12c40, 0x138043e0c20f40d010054b4013e0c2270031e86f138034a0f52803d0100400105414011e801558f5, 0x3c8c90087e100024a03d0800d01003001510055d4a0a00092d3d49c00d56430e01e86f0155121c5a, 0xc0021c01534055154d4c4f2324044a10035ca00109c2307e1600421c63100033e03d0800d01005, 0x800d00c03000f53807e009563107a00c710800235c63160170100435c7e008c41e8023807105c03, 0xc00544013c871004f21bc4b00ce01601700c871000d00c04000c4380981bc03544d73106301087, 0xc0300087558e02600335c7e160031e86310017010710800d00c043807e0087a100025582003403, 0xce02707e1600435c6f12c031e86310017011560f420034040147a12c0235c981f83d010e01c417, 0x12d00d055590c009313249c00d515345a138044b4a00f420010c223c7e05c04014004955126071, 0x9c4a0f5008a0260024190023c7e0108c18c5800c04000c93e0c21c4034a07a1bc031604e00803, 0x4007a18c042305813803418c223c7e0f405014a01c4024a10018c032607a1bc4e0110623c3d00c04, 0x3d49c1f8032608c1680335c63160170107a1384003404014003d8f52807100d4d4c4f82606f01528, 0x800d00c04000980050c4a001534f8008a01c4024c4f22304b011512705805c0401400558f232402, 0x23c012805a160033244b0092835c6310017014f81c420034040148f160023244b008631001700d28, 0x380981c40421c5a1604e0103d080021bc4005c03014980048c16002100011682000804000c900500, 0x23c6f1380421c2003403014c4005512306300d313246f138040800d0080400106004f52708c00931, 0x23c8c0092d3c88700ce03247a138043e0c21c42001005000d73240135cc4260035453123063010e0, 0x128168011bc4b0085805c024a040034030105a160024a06f12c4001002000710052d008c453401, 0x94d4c4f23246f12c06418e023c5805c0521c40034030148f230024c4c91c403418871685801003, 0x8981684e00d280f420034040152818c021e86f138031c4200340300c0041801270a01c4022305a, 0x168580114d4c4f23246f1384b01d281e86310017014f83083d0800d01406280710088f1bc021e863, 0x12d3808f2307e01551280981c40441887] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2002004002000000000000000000000000000200000010000000000000000000000000000000000000000800000 [0x5a545008d52e0025755205c0300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2020000000002200000000000040000000002000000011000000000000000000000000000000000000000002000 [0x161005694e4024d5022e003364b40340301000] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks181 5 0x2200000000180000000000000000100000000001000000100000000000000000000010000000000000000800200 [0x500015a565330034fc5805c033e0b00240301000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x2200000000000000000000000000000000002000000001000000000000000000000000000000000001000000000 [0x1692d002594d90900300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 7 0x2020800200186202180018008050024024002201204000020011400908214000000040018000000000000000200 [0x2b48c00927364d521c04010004d53542c025a5183c80345ca0009273649a23004010005840256c0c, 0x4fd69460f200d4d3d4d935404398cc2800349d0b2b48c011173249a21c7c0140545c015a4f233003, 0x240400c004e4e90054d2b4024a0cc2800342c8c12c03010e93300242cad23003008003d40150002, 0x3a40245cc92b4034a102330a00114d3d4d9204044e90b2304b02405014f5004e9330c900d3a3648c, 0xf23a4e6008ad0052742c8c1680400c004a0e9004ad00500280023089a1f003010005a40350135, 0xd4d42cad00d273309a1f0043d4a0168033088c12c03015270050b3a402308ad268032805a00804, 0x49c015a5173c8033644c008c22304b00c045a5273640345cc212c03008004b401584024d5003a4e6, 0x240501528005172b4025a5273645a010c21e84b0240401128005173087a00c5a004030013a0052d, 0xcd53087c1e80901405001695a51700928400f2330044e9272b48c010d921c5a13004354c21e84b, 0x324ad270044b50b23c8c01127364d521c5a02406010004a0ad004a026802585003a4810112d21c4c, 0x1f07a0112d3249c21c4c01405364a0009613d49c00d173549a1f00400c0042c014613a3a4e600d17, 0x5173d4d53089a014871684c00c030013a009025854d3d403400cc2809a0113a3648c2040445cd5, 0x3084b02405014ad268022040121c5a1300345cc93084b0100420401324ad1300300800354013992d, 0x8c226802364a01300300c00584013c92d3540245cad268035854d3d4810110b21c5a130043a4c9, 0x364a0130033088c12c03014005850b004e926802308ad1e8032804c00927364d5168090140549d0b, 0x1400354e9330024e4ad0093a49c8f2307c0150b3248713004010003d52d0053949d0b00d1726802, 0x2307c014d921c5a13004324c21e84b02405018e6004c92b4024008f0093a42c8c20404330a013003, 0x4b4e6330a00113945cad270045353a42d003a481019272688f] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2020040000000000000000000000040000002000000000000000000000000000000000000000000001100000000 [0x58401558f600824004d9080020116100424004f60800200c005a401] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2020002000000020000000000000000000000000000010000000000000000000000000000000000001000000000 [0x161005695453100cb80900200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2020042000000020000000000040000000002000000011000000000000000000000000000000000000000002000 [0x558015853100969545022e004364b40340301000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 7 0x2022042000182200000002000044064004000801014001120011101928250008000000040012100020100840200 [0x48c1f8022d0200240300c004fc014d4fe005153c88900c7e1003d00c2004802010005440357413, 0x8044540121c38008810800200c005a40135cb4004f22308900d692c07e1000421c2002403010b0, 0x2708c1f8042c0a01003d0a405454890e012010b42042002404015150048c0e0023c8870a40320420, 0x2304e00c03000f50053f454ad008a0240023f8c21f0032604e0080400169015404fcfe3c88701169, 0x240033088c008b01384000c0400115330a0008b42b47e00cb0138022608c0a403010cc004ad00498, 0x1f0042608c138033f8400a40301000398ad240023f8cc3107c010982304e00c03000f53f801330a0, 0x5a402584c22d0ad00cfe330c4260042c07e1f0033c88c2244e010a0240400a404014ad004c43087e, 0x2244e04803014900048c004f60f4022d01200804001393f8f6308900104e00535280980f40400c00, 0x4cc004b42307e00c03000f6005390093f545023d8033f8f224003308b4230034d4a02603d0a405, 0x800901005330013d4b41f8032608c2044e01003000f6330012c07e008f5048022d08c02403010f5, 0x2307c008d73107e0f40400800398014e502330a000cf52c07e00cad2302900d352604e048042d081, 0x13840010a00f42000c0500115330c4240033d8b00f4033d47e05c03558d72d0120108c1f00900c05, 0x4fe35c982400421c6f1383801003000f500d0235ccc240035a55123c8c010fe3089c21c042c081, 0x498004902240221c6f1003801004000b42b40130887008fe35c981f8042044e1000301000398ad, 0x310c20800901805000f2308ad240033f8d72607e010b02046f100042244e0480321c3802403014b0, 0xf4042244e04803558810800901005000fe2b401544b02800335c7e10017011352603804804558f6, 0x28002230012c0871bc033d4811002905c054d48f0e01201005000c45a551230033986f008f52c0a0, 0x2408900cb01f0023d88f1bc380109c21c400a404014cc00489004b021c6f1000400c004d4012d0e6, 0x1400544f62b49000c810053535ca00f4042606f13838010c221c7c08009014050016933098008a0, 0xcc223c1700d560801200c05000b0240890087c004e63306f00d563d4c21f8400f4062b42004803, 0x1404000f6330012b48c2247e0106f10002558c221c2002405010004d4cc005352709000c9823038, 0x3088f1f87c0109823081138041003d0a403014003989c004d73307c00c982304e00cf52047e10017, 0xe01201005000902b49c008c223c8c1f804558811bc4e010871f0380240401000280d72b40221c01, 0x204400a417014891383804804308871f020024050188c004871f0023d47e0f4032046f05c0323c4e, 0xad2708c00cd7330981bc045588f1f83d010f5] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 7 0x202200200200602208009a01044406402000020021000010001110080000000800825001a000120400010840000 [0x100426001130013c81c00803000f6005273d801260014b4a013035010fe07002010005a40258410, 0x3d8a0011172605d00d2d130350b80446c4b070120100545cf2008fe260024b4a01300346c4b07012, 0x1182c0013d4350085a0701200c033d4b0168030040046c014e4024c4054e939460fe3c80454502, 0x85a1302e00c040011b46d17008b0168023d435008d51241c04804011172c0023d4d50d41201002, 0xe0350480401000460f52c0024b44c0d42e0105a0701200c03001395453940803454f5354032c06f, 0x140545cf52c0034b44c0086f0e0023545a0701201004001024b4b02800345cf5270031bc4c008d5, 0xc38048020100049c025752d3d49c00d17430b01bc042805a13003544380d42e011153544907012, 0x45463008a01604c04804011170051532402130120080300151004fe4c4fe3c80345ca00089c1604c, 0x514054e5313c8c900d512c0a000d6945c6300c9c1604c00d15354490e01201405324015a5172c003, 0x803000b02c0013d45d168033a417008030011b009313d4013a4c4174030b817008630480201000, 0x3244c00c6307002008003d4013d8c4174023d435008e905c021681c04803010c41740205c010d412, 0x10002c0e9310023244c0b80346c630700300c003d4c9004e91303500c5d1681c00c6305c02010e9, 0x46c6300cc4174023a44c0d4033242e05c031681c048030151b324023105d0086305c021303504803, 0x3a417008030011b0093146c01515063f80345cf53c8033246f1744c011151241c04804014005452d, 0x90623c5805c041241c04803011271680223c35048030080045c0131127418b000cf53545d16804, 0x4180240917418b000d274605d168043d435008e923c5805c0435449070120100549cb0168033d435, 0x1bc4c00c02000f5004fe3d401354630084c004e93246f0e004010f5354023a46f130030080046c01, 0x1604c00ce92606f0e0043546312c1c04805014c9005172c06f00c581300218c4b0480301063004c9, 0x1241200c04000f23a4981bc0331063009271242e00c03000f500d455152d46cc9011173d4b000c5a, 0x10d51241200c0549c63008981bc5d00c490480200c00270e9310981740418c58009270b81700cd5, 0x46d1831063014c91bc4c00ce93545d1243801404001063109800863160023a45d12c0349c6f0b817, 0x13002460e91241c01004000f53d4f2008980044c004e927058070040100049c023d8f53c89c00d69, 0xf2004b05a4f23240346098168032704c0d4033a4d5174490700518c5805c030149800463004c9, 0x454c91744b010631601700d1b23c380d41201405310011744c008631601700d1b260380d41201404, 0x430c40056949d18168041bc4b0e00345ce916017010490701200c050012d460fe310980109c13002, 0xb8170100523c0118c012805a1600335449070030108f0046316002354490700300c002600132401, 0x46c980e0033f8e9070030100049c013d498004a016858130044546312c033a4d517449070055a48f, 0xe03504805014003c8980051b3106300cc91300223c6f0e02e011183f8e91241c014053100113001, 0x460981745a011151243804804014002711b18c023a4c42605d010a0168581300449c2e05c0335449, 0x45cc91744b014fe3a4980e0350152723c6f0b817015153544907012014062800123c6f0092718c02, 0x11b460c418c042805a1604c01169] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2200000000000000000000000000000000000000000001000000001000000000000000000000000001100002000 [0x5a4b40096509002240200340300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2200000000000200000000000000000000000001000000000000000000000000000000000002000000000000000 [0x16933002595350f40300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2200000000000000000000000440000000000000000000000001000000000000000000000000000001000000000 [0x165005694089c00d060900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2200000000000000000000000404000000000001000000000000000000000000000000000000000001000000000 [0x169005653f8cc00d060900200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2200000000000020000000000000000000000000000001000001000000040000000000000000000000100000000 [0x16500531005692707e00cb40800201000] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2200000000002200000000000400000000000000000010000010000000000000000000000000000001000000000 [0x169594024e535418a0010b80900200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2200000000002000000000000010000000000001000000000000000000000000000000000002000000000000000 [0x1694e402400cc009650f40200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2200000000100000000000000004100000000201000000000000000000000000000000000000000000000000200 [0x169594023f8f833003500d50240300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks181 5 0x2200004200100000000000000000000000000000000001100000000008000000000000000000000000000000000 [0x54801500015a54d2d003594b021c0301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2200000200000002000000000004000000000001000010000000000020000000000000000000000000000000000 [0x5952d3f8cc01169534b82240400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2200000200000000000000000004000000000000000000000000000000000000000000000012000000000000000 [0x169005653f802534400f40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2200000200000000000000000000000000000000000000000000000800000000000000000002000001000000000 [0x1690048f0f4025954d0900300c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2200000200000002000000000000000000000000000000000000000000000000000000000000000001000000000 [0x169005655352d0900400800] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 5 0x2200000200080000000000000004100000000000000001000000000000000000008000000000000000000000200 [0x5a565534034fcfe3e0032d0630240300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 6 0x2200000200002202000000000414000000000001000010000010100820000000000000000012000001000000000 [0x15392808900d0623c400f404535002e024010053f8014d4a02603d0112d419000900400c005a401, 0x135005654b4fe33098] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 5 0x2200002000000000000000000000000000000000000011000000000000000000000000000000000000000000000 [0xb800569595512d00400800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks181 5 0x2220000000000200000000000000000000000000000000000000000000040000000000000000000000000000000 [0x5a4014d401595611f80300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2202000200000002000010000000000000000000000001000000000000000000000010000000000000000000000 [0x5a4015352d0095d46002594b41600301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2202000002000000000000000000000000000001000000000000000000000000000000000000000000000800000 [0x5a56551403574cc05c0300800] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 6 0x2202006202180002000010000004100000000201004011100000000028000000008010000000100000000800200 [0x3e0b022404594b418c5801151354870e009014043f8f800858004d521c380240400c005a40157403, 0x2d05805c0300c00460014b55233002534890093f3548700d51500631601701404001454fcfe0094d, 0x1601701551500d521c3802406014f8308025a4b8224032d05805c035483802403010f8004890e002, 0x5493f460033f8f8330c201169534b82c089015652d063] (by decide +kernel))
              (.empty)
              (.empty)))
          (.node (GraphRow.ofTrace masks181 6 0x2220042000002220000080000440040000002000000011000011001000040000000000000000000001100002000 [0x1f804364b80900d010040013954539408035a51b2d0034d4f628090010d92e024034040100058403, 0x10042e00146c9c009020800200cb80051b08002008004c4015940141965005313d89000d5646cb4, 0x3d8a00196946c9c1f804364b809003558900800d0100546c012e0015a5514c50227005364b40800d, 0x1652d002545354c502] (by decide +kernel))
            (.node (GraphRow.ofTrace masks181 5 0x2220000000002000000000000000040000000000000000000000000000000000000000000000000000100000000 [0x165584025a539008f60800200c00] (by decide +kernel))
              (.empty)
              (.empty))
            (.node (GraphRow.ofTrace masks181 7 0x2602000200082202100008000654004000000001080010024011500820040008000210050012020401400840000 [0x408c7009172709a00d4d4e4981bc4e014054d40145c01594c70094d3f8f22700401000574015980f, 0x4a0c7130240100431caa0093f4008900d281304000c03001170053500d5d595350092d3f8f233004, 0x48030100045d65004fe2a8024fc89009172707e16004010004a0aa0053f400f2224045a47e10003, 0x4fcf2270890147e1003d00cc72a82400d652805813012014052a80153500224034fcfe1000331c4c, 0x44e04802008002e0013300145d394a0021744e00905408b80d40400c00594034fd4d400fe00d69, 0xb80200c00414b80054d4d44e00d284082e00c350881200c045344e009350b8020d4220480300c2e, 0x408cc280042e0ad1f803535394d44e0105d0b82400c980d422048040152828002535392604e0107e, 0x224044a06f100170105813822048040156945c024a0c7008ad224021bc4008803010004d4014b528, 0x1002000ad00500400012b4011bc4c008c70902200c0400135009695a51700939408c700d052e0ad, 0x2809a2603d015060d424088040146f004581384c00cc70f40226035088030106f1380231c980f422, 0x31c4c00c4008802010c72a802224011002200803000cc0053500d173f8ad0086f004581384c00cc7, 0x23c0131c2e088030080053401330fe2a8025344c100032244e0881201003001022a8014008900928, 0x2240423c4e100034a0c71302e010350881200c0531cb82a80323c4e100032242e008350881200c04, 0x53401414cc005003c8aa00cad2247e00d281bc4c1000431c5d0902201005001353f8aa0094d400b8, 0xc9c26802594c72606f011391604e00d0623c7e0f42e0140531c9a008a01600223c7e0b80300c00, 0x1bc0126824008581384c04804010003f9650049a004ad224021bc4e13003010004180340928400a0, 0x1f8031bc40009655344c090041604e0881201005260012240110001594581301201004000aa22401, 0x1000594014a139005653309800d06280400f4042702e05c031384c04803014002e09a260022b489, 0x1002a801418fe23c032b49c2247e01098174021604e08803014aa0050623c02270890085d13802, 0x23c3504803010002a801330ad270021604e13003174400f403594c71bc2e05c05260350881201005, 0x2814d2b49c224044e4581380323c7e1003d010c70b82400c350881200c05160014e440008890b802, 0x1384c100064187e0d42e08805014002694d004fe2b49c1f8043c88f1bc4e0105d0b8240880401000, 0xf4045945813024010c723c6f0b81701506260350881201406594fe008f2224024e4580094d1bc5d, 0x3f8ad2a89c1f8054e4f22244e0114d17440] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source181
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private def sourceTable181 : GraphTable masks181 :=
  .node (GraphRow.ofTrace masks181 5 0x200000200000000000000000000000000000000000000400800000020000040000000000000000800000 [0x23c015345a009352687105c0400c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks181 5 0x2000080010004000000000000000000000010000000000000000000000000000000000000000 [0x10c3f8024b51b2800300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x8000000000000000000000100010000000000000000000000000000000000000000 [0x10b004b02800200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x4000000000200000000000000000000000000040000000000000000000000 [0xf2324021680100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000000000010000000000000000000000100000000 [0x3107c0800300400] (by decide +kernel))
            (source181Chunk00)
            (source181Chunk01))
          (.node (GraphRow.ofTrace masks181 5 0x10000000000800000000000000000000000000000000000000000000000000000 [0x10035c0200400] (by decide +kernel))
            (source181Chunk02)
            (source181Chunk03)))
        (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000000000100000000008000000000000000400000000000 [0x2600149c6f0b80300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x8000000100000000000000000000000000100000000000000000000000000000000000 [0x1173e0022300100800] (by decide +kernel))
            (source181Chunk04)
            (source181Chunk05))
          (.node (GraphRow.ofTrace masks181 5 0x80010010000000000000000000000000000100000000000000000012000000000000000000 [0x12743002460980084c1240200c00] (by decide +kernel))
            (source181Chunk06)
            (source181Chunk07))))
      (.node (GraphRow.ofTrace masks181 5 0x80000000000000000000000000000010000000000000000010000000000000000000000000800000 [0x3107c0093f05c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000000010000000000000000001000000000000000000000000000000000000000000000000000 [0x139460023300100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x200000000000400000000000800000000000000000000000000000000040000000000000000000 [0x418d7009351380200800] (by decide +kernel))
            (source181Chunk08)
            (source181Chunk09))
          (.node (GraphRow.ofTrace masks181 5 0x4000000000010000000000100000000000000010000000000000000000000000000000000800000 [0x4e801430e0008a005c0200c00] (by decide +kernel))
            (source181Chunk10)
            (source181Chunk11)))
        (.node (GraphRow.ofTrace masks181 5 0x100020000000000000100000000800200000000000000000000020000000000000000000000000000 [0x500d7009313e0c91c40400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x80002000000000000004000000000000000000000000000000008000200000000000021000000000 [0x4fc6f008f20a4024b45d0900300c00] (by decide +kernel))
            (source181Chunk12)
            (source181Chunk13))
          (.node (GraphRow.ofTrace masks181 5 0x2002000080000010000000000000000000000000001100000000008000040000000020000000000000 [0x9c005394306f00d2716802260350080449c01270014e4981bc0300c0051401] (by decide +kernel))
            (source181Chunk14)
            (source181Chunk15)))))
    (.node (GraphRow.ofTrace masks181 5 0x2002002000002000000000000000000000000000010000000000000000000008000000000000000000000000 [0x575452e0035452d18c0300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks181 5 0x42000002000000000000040000000000000000000000010000000000000000000000000000001000002000 [0x5580154539408a0010240340200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x2000080000080000000000004000000000000000000000000000000000000000000000000000000000000 [0x545270093f3c80200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000100020002000000000004000000000000000000000000000000000000000000 [0x3e001544e9008d92a80200c00] (by decide +kernel))
            (source181Chunk16)
            (source181Chunk17))
          (.node (GraphRow.ofTrace masks181 5 0x4000002000080018000000000000000000000000000000000000000000000000000010000020000000000 [0x15245c024e527460400a40500800] (by decide +kernel))
            (source181Chunk18)
            (source181Chunk19)))
        (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000020000100000000000000000000000000000000000000000000000000000000 [0xf50055d3800200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x800000080000000000000000000000000000004000000000000000000000000010000000000000000000000 [0x3080156d3f1600300800] (by decide +kernel))
            (source181Chunk20)
            (source181Chunk21))
          (.node (GraphRow.ofTrace masks181 5 0x2000000004020000000000000100000000000210000000000000000000000000040000000000000000000000 [0x13a00531324023e0c40095d1680201000] (by decide +kernel))
            (source181Chunk22)
            (source181Chunk23))))
      (.node (GraphRow.ofTrace masks181 5 0x2000000000000000000000000000040000000000004000000000000000000000000000040000000000000000000 [0x169004f6308021380100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks181 5 0x200000000000000000000000000000000000001000000000000100000000000000000000010000001000000000 [0x3309800840005650900200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x20000000002000100010000000000024000001000000000000000000000000000000000000000000000000000 [0x1394a11800d613a4e63300400800] (by decide +kernel))
            (source181Chunk24)
            (source181Chunk25))
          (.node (GraphRow.ofTrace masks181 5 0x200002000180000000010000000000000000000000000000000000000000000008000000000000000000000000 [0x4fc01595515011818c0500800] (by decide +kernel))
            (source181Chunk26)
            (source181Chunk27)))
        (.node (GraphRow.ofTrace masks181 5 0x2000002000000200000080000040040000000000000010000010001000000000000000000000000001000002000 [0x11b005695450200d353d8a0240042e0240340301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks181 5 0x2000000000000200100000000000000000000800014000000000000000000000000000040000000000000002000 [0x5a4014a0d7008c4308024d44e0340301000] (by decide +kernel))
            (source181Chunk28)
            (source181Chunk29))
          (.node (GraphRow.ofTrace masks181 5 0x2002000000000000000000000000000000000000000000100000000008040000000000000000000000000000000 [0x5740121c015a4b01f80300c00] (by decide +kernel))
            (source181Chunk30)
            (source181Chunk31)))))

private theorem firstChecked181 : batchFirst masks181 orbits181 sourceTable181 7 := by
  decide +kernel

private theorem secondChecked181 : batchSecond masks181 orbits181 sourceTable181 5 := by
  decide +kernel

private theorem thirdChecked181_1 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 1 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 1 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181_2 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 2 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 2 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181_3 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 3 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 3 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181_4 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 4 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 4 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181_6 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 6 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 6 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181_7 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 7 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 7 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181_9 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 9 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 9 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181_12 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 12 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 12 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181_17 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 17 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 17 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181_18 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 18 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 18 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181_21 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 21 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 21 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181_36 :
    ∀ w : ZMod 181, w ≠ 0 → w ≠ 36 →
      sourceTable181.has 5 (masks181.source 0 &&& masks181.source 36 &&& masks181.source w) = true := by
  decide +kernel

private theorem thirdChecked181 : batchThird masks181 orbits181 sourceTable181 4 := by
  intro z w rep h0 hz
  have cases : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 6 ∨ z = 7 ∨ z = 9 ∨ z = 12 ∨ z = 17 ∨ z = 18 ∨ z = 21 ∨ z = 36 := by
    simpa only [orbits181, makeOrbits, Finset.mem_insert, Finset.mem_singleton] using rep
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdChecked181_1 w h0 hz
  · exact thirdChecked181_2 w h0 hz
  · exact thirdChecked181_3 w h0 hz
  · exact thirdChecked181_4 w h0 hz
  · exact thirdChecked181_6 w h0 hz
  · exact thirdChecked181_7 w h0 hz
  · exact thirdChecked181_9 w h0 hz
  · exact thirdChecked181_12 w h0 hz
  · exact thirdChecked181_17 w h0 hz
  · exact thirdChecked181_18 w h0 hz
  · exact thirdChecked181_21 w h0 hz
  · exact thirdChecked181_36 w h0 hz

theorem kernel181_sourceCap1 {S : Finset (ZMod 181 × Bool)} {X : Finset (ZMod 181)}
    (h : signed181.coherent S) (src : signed181.sourced X S) (sz : X.Nonempty) :
    S.card ≤ 7 :=
  sourceCap1 masks181 orbits181 7 sourceTable181.sound firstChecked181 h src sz

theorem kernel181_sourceCap2 {S : Finset (ZMod 181 × Bool)} {X : Finset (ZMod 181)}
    (h : signed181.coherent S) (src : signed181.sourced X S) (sz : 2 ≤ X.card) :
    S.card ≤ 5 :=
  sourceCap2 masks181 orbits181 5 sourceTable181.sound secondChecked181 h src sz

theorem kernel181_sourceCap3 {S : Finset (ZMod 181 × Bool)} {X : Finset (ZMod 181)}
    (h : signed181.coherent S) (src : signed181.sourced X S) (sz : 3 ≤ X.card) :
    S.card ≤ 4 :=
  sourceCap3 masks181 orbits181 4 sourceTable181.sound thirdChecked181 h src sz

end Lean214.Graph144


-- Source module: AuxGraphSources181
open Lean214.Graph144

theorem solution
    (label : ZMod 181 → Option Bool)
    (given : ∀ d, label d =
      if decide (0x26228462021862221a009a018654164024102a0129421112401150192825402800825005a012120421510842200 / 2^(2*d.val) % 2 = 1) then some false
      else if decide (0x26228462021862221a009a018654164024102a0129421112401150192825402800825005a012120421510842200 / 2^(2*d.val+1) % 2 = 1) then some true else none)
    (S : Finset (ZMod 181 × Bool))
    (coherent : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      label (y.1-x.1) = some y.2 ∨ label (x.1-y.1) = some x.2) :
    ∀ X : Finset (ZMod 181),
      (∀ x ∈ X, ∀ y ∈ S, label (y.1-x) = some y.2) →
      (X.Nonempty → S.card ≤ 7) ∧ (2 ≤ X.card → S.card ≤ 5) ∧
      (3 ≤ X.card → S.card ≤ 4) := by
  have eq : label = signed181.label := funext given
  subst label
  intro X hX
  exact ⟨kernel181_sourceCap1 coherent hX, kernel181_sourceCap2 coherent hX, kernel181_sourceCap3 coherent hX⟩


#print axioms solution
