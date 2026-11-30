-- Prove2me | solution 1 for SensitivityCampaign.signedSources145
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-11-29T10:18:55.197043+00:00
-- url     : https://prove2.me/submissions/bb3fcef2-689e-4ad0-901a-40ec1b83251a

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

def raw145 : Raw := ⟨0x100082984aa4624a1064442a1404116521a025021001245420288809208204008401459a0, 0x10cfbe9b4aa7624a1c64442a17f71d65e1af250e1f3de757e02bbb39e0b23700b4c1459ac, 0x1f3082987aa46e7ad36777ead404d1652da0e5f2d0c124542fe888c92f8ec4ff873d759a0⟩

def signed145 : Signed 145 := raw145.signed (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

def masks145 : Masks signed145 := raw145.masks (by decide +kernel)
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

private def exponent145 : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 6, 6, 2, 5, 1, 0, 2, 0, 0, 0, 2, 0, 5, 1, 0, 6, 6, 6, 4, 2, 4, 4, 1, 2, 0, 0, 3, 2, 5, 6, 5, 1, 6, 6, 3, 2, 2, 5, 3, 5, 1, 1, 3, 0, 2, 6, 5, 6, 6, 6, 3, 4, 4, 2, 4, 4, 4, 4, 1, 1, 1, 2, 5, 6, 6, 6, 2, 1, 1, 1, 2, 5, 0, 5, 3, 5, 1, 1, 3, 6, 5, 6, 3, 2, 4, 1, 3, 2, 4, 5, 3, 4, 4, 4, 1, 1, 5, 6, 3, 2, 2, 0, 3, 1, 2, 5, 3, 5, 2, 5, 3, 6, 1, 6, 3, 3, 5, 2, 3, 3, 4, 1, 3, 5, 4, 4, 3, 4, 4, 4]

def orbits145 : Orbits signed145 :=
  makeOrbits signed145 {1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 20, 22, 23, 24, 26, 29, 39, 40, 58, 87, 116} 16 136
    (fun d => exponent145[d.val]!) (by decide +kernel) (by decide +kernel) (by decide +kernel)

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


-- Source module: Graph144Source145Chunks.Chunk00
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk00 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x8000000020000000000000 [0x15c010d40100800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x20000000000000080 [0x1040101c0100800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x4100 [0xe0200200400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x880 [0x2c0101c0100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x80 [0x1c0100400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20 [0x140100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x0 [0x0] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800 [0x2c0100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0xa0 [0x70140200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1080 [0xc01c0200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1020 [0x30010140100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000 [0x300100400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4080 [0x380101c0100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000 [0x380100400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x400000000020 [0xb8010140100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x104000 [0x140380200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100100 [0x50010200100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000a0 [0x14004070140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800004000 [0x230380200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40001000 [0x78010300100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000100 [0x3b0200200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000 [0xec0100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000820 [0xb004350140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000004100 [0x3b0040e0200200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x80100000000000040000 [0x4f004440480200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000140000 [0x47050020480100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20800000000000080 [0x104010ec0101c0100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000800000020 [0x41004230140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000004000 [0x410380200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100800000000000880 [0x1103b02c0301c0100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000040000 [0x440480200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000a0 [0x4f004070140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x80000000000000000000 [0x13c0100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800000000044800 [0x11c010ec120080e02c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x80000000000000040000 [0x4f0480200400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000000000041000 [0x15c120300300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800820000000000000000 [0x47004531040200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800100000000000000000 [0x531100200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000800000000000800 [0x530043b02c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000001000 [0x570300200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000 [0x15c0100400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000400000000000 [0x570b80200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000040100080 [0x78140085701c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000100000 [0x15c010500100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x80000000004000000000a0 [0x15c2e008070140200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x2020000000000000000000000 [0x611640200400] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x20800000000000040001000 [0x1640114c01078010300101000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20000000000000000104000 [0x164140380300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000 [0x1640100400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8080000000000000100000 [0x5713c020500100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000020000000000000000 [0x15c011040100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000040100 [0x59004120200200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000001000 [0x164010300100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000020000000000144000 [0x5905002104120380300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000800000800000000 [0x590ec0208c0100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000400040000000 [0x590042e0780200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20800000000000040000000 [0x1640114c010780100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20080000000000000040000 [0x590044f0480200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000040000 [0x184010480100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000100 [0x184010200100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000020 [0x184010140100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000 [0x1840100400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000001000 [0x184010300100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000800 [0x1840102c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000080000000000000000800 [0x610044f02c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000080000000000000000000 [0x6113c0200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000041080 [0x61004120040c01c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000080000000000000001000 [0x6113c020300100800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x4000000000000820000000004000 [0xec011b8350380300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000100000 [0x6a0500200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x100000000000000000800000000 [0x6808c0200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000020 [0x680140200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000 [0x1a00100400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000041000 [0x1a8120300300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000004000 [0x6a0380200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x402000000000000000000000000 [0x6a1840200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000800000000000000041800 [0x14c01048011a80c02c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000400000000000 [0x6a0b80200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x500000000000000000000000000 [0x1a8011a00100800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20000000800000000000000000080 [0x1c45301c0300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4400000000000000000000001000 [0x6e0046a0300200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000020000800800000000004000 [0x1b80111c3b008590380200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000008000020020000000000000 [0x6e00457004410d40200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000080000000000000000820 [0x13c0b008710140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000000 [0x1c40100400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x100000020000000000000000000000 [0x1d0011640100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000 [0x1d00100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000800000020000000000000 [0x71004530d40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000020000000000000000040100 [0x7400459004120200200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk01
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk01 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x200400000000000000000000020000000000000 [0x8e004990d40200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x400000020040000000000000000000000000 [0x710048e1980200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x2000000000008000020020000000000100 [0x15c01214410d4030200100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000100800 [0x850041402c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000800 [0x2140102c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000100000000000000000 [0x801100200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000000000800000000000000 [0x800ec0200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000100000 [0x214010500100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000040020 [0x12004850140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000020000000000000100 [0x85104020200100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000020000000004080 [0x38012143501c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000020000000000080 [0x2143501c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000008000000800000000004000 [0x8515c020ec010380100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000080000000000000000000 [0x2140113c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000020000000001000 [0x8e004350300200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000020 [0x238010140100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000020000000000000000 [0x8c1040200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000004000008000000000000000000000 [0x6e0048515c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000004120 [0x23801038080140300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000001000 [0x8e0300200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x400000000100000000000000000000000000 [0x8e1a00200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000800000020000000000000 [0x8e004530d40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000080000000000000000000 [0x8e13c0200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000020000000080000000000000000000 [0x710048e13c0200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x2000000000000008000000800000000000000 [0x2440115c010ec0100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000020000000004000 [0x91004350380200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x402000020040000000000000000000001000 [0x851c402238660300300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x402000020040000000000000000000000000 [0x1c401238851980300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x402000000000000800000000000000000000 [0x8e2140214c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000004020 [0x2440e0140300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000004000 [0x910380200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000020000000040100000 [0x244410081e0500200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000020000000000004000 [0x244410380300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000800400000000000 [0x910043b0b80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000800100000000000000880 [0x244011100b0085301c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2002000004000000000020800000000004100 [0x214410086e0ec022440e0200300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000020000000000100000000000000000 [0x911c4021100100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000004000000000020020000000000100 [0x1b80110435008910200200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000100000000000000000800000000 [0x2446808c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2002000004000000000020000000000000000 [0x1b801244851040300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000020000000000100000000000000800 [0x244710084402c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000000020040000000000000000000000000 [0x71004991980200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000020 [0x990140200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000 [0x2640100400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200002000020000000000000000000000000000 [0x99004851c40200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x1000000000100000000080000000000000001000 [0x740044f0049c0300200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000 [0x2700100400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000100000000000000000000004000 [0x26c680380300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000100080 [0x140049b01c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000080 [0x9b01c0200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200402000000000000000000020000000000000 [0x23801264850d40300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000002000000000000000000000000 [0x26c011840100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000040000080 [0x1e0049b01c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000100000000000000000000000000100 [0x740049b0200200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000400020000000000000000000000 [0x6a0049b1640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000100000000000000000800000000 [0x26c6808c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x802000000000000000000000000000000000020 [0x9b004910140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800400000000000000000000000000000100080 [0x238140089b01c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000104000 [0x9c004140380200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000120 [0x9c004080140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000100 [0x270010200100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000080 [0x9c01c0200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000004000 [0x270010380100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000001000 [0x9c0300200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000008000000000000000000000 [0x9c15c0200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000020000000100080 [0x270140083501c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000400040000000 [0x9c0042e0780200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000400000000000000000000000000 [0x9c1a80200400] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x20000000000100000000000820000000000104000 [0x470047410402284140380300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20000000000000002000000000000000000000000 [0x284011840100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000000400000000000 [0x284010b80100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000000000040000000 [0xa10780200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000002000000000000000000020000000000020 [0x27001214350140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000800000000000040000000 [0x53004a10780200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000020400000000000 [0xa10d4020b80100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000020000000000000000000040000000 [0x71004a10780200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000020000000000000000000000000000 [0xa11c40200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000004000000000000000000000044000 [0xa11b8120380400400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000020000000000000000400040000000 [0x284710082e0780200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x100000000000000100000000000000000000000020 [0x290680140300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000100000000000000080 [0xa41100201c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000100000000000000000 [0xa41100200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000000000000 [0x2900100400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000100000000000000000000000000 [0xa41a00200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000100000000000100000 [0x44004a40500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x100000000000100000000000100020400000000800 [0x35004740b8022904402c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000020000020000000800000000000000 [0x29071008590ec0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000004000000080000000000000000000 [0x2906e13c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000000100000000000000000000000000000000 [0xa42000200400] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk02
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk02 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x10000000000000000000000000000000000000100000 [0xac0500200400] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x2000000000100000000000080000000000000000000 [0xa92000213c0100800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x400000000000020000000000000000000000000800 [0xa60047102c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x120000000000000002000000000000000000000000 [0xa4284021840100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x100800000000000000000000000000000000000020 [0x2909b0140300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100800000000000000000000000000000000000000 [0xa426c0200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100002000000000000000000000000000000004020 [0x290012440e0140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100800000100000000008000000000000000100080 [0x80004a40500226c5701c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100800000000000100000000020000000000004020 [0x290410089b1a00e0140400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000040000100 [0x2981e0200300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x120200000000000000000080000000000000000000 [0x28499008a413c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x120002000000000000000000000000000000000000 [0xa4284022440100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000400000000000000000000000080 [0x2986a01c0300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000002000000000000000000000000 [0xa61840200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000100000000000000100 [0xa9004440200200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x400800000000100000020000000000000040000000 [0x9b16402298740780300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000400100020002000000000000000000000820 [0x8e004a6184022000b008710140201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000100020000000000000000000000000800 [0x298800087102c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x401000000000000400008000000000000000000000 [0x1a8012989c15c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x401000000000000000008000000000000000000000 [0x2989c15c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000004002000000000000000000000000 [0x6e004a91840200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000000000020020000000000080 [0x1b801104012a43501c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000000000000820000000000000 [0x2a43b0086e0d40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000100000000000000000000000000000 [0x2a4011d00100800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000040000 [0xaa0480200400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2001000000000000000008000000000000040000000 [0x27057008a90780200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000002000000000000000000000800000000000000 [0x91004a90ec0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000002000000000000000000000000000000004100 [0x2a4012440e0200300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000002000004000000000000800000000004080 [0xa90ec021b80e0088501c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000002000000004000000000000000000000000080 [0x910046e004a901c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000002000000000000008000000000000000000000 [0x2a4012440115c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2100000000000020000000000000000000000000000 [0xa9004a41c40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2100000000000004000008080000000000000100000 [0xa90045713c022906e0500300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2100000000000000002000000000000000000100000 [0x2a461008a40500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000080 [0x2a80101c0100800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x6000000400000000002000000000000000000000000 [0x2a88e008a91840200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000104000000000000800000000004800 [0x2a8740ec031b80e02c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000008800000000000000000000 [0x57004aa14c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000080000000000000000000 [0x2a80113c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4020000000000004000000000800000000000100800 [0x2a847008a11b81402c0400800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4001000000000100000000080000000000000000000 [0x2a8740089c13c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x10000000000000000000000000000000000000001080 [0xac0040c01c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x10000000000000000000000000000000000000000000 [0x2b00100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x6000000400000100002000000000000000000000000 [0x238012a874008a91840200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x10000000000000000000000000000000000000044000 [0x2b0120380300400] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x100000000000000100000000000100000000000000800 [0x2c0740084402c0200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x10021000000000000000008000000000400000000000 [0x284012b09c008570b80200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x10000000002000000000000000000000000000001000 [0x85004ac0300200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x10000000000000000040000800000000000000000000 [0xac1980214c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x10000000000000000040000000000000000000000000 [0xac1980200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x10000000000000000000020000000000000000000000 [0xac1640200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x10000000000000020000000800000000000000000000 [0xac0047114c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x10000000000000004000000000800000000000000000 [0xac1b80211c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x10000000400000000400000000000000000000000000 [0xac0048e1a80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x10000000002000020000000000000000000000000000 [0xac004851c40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x10000000002000000000000000000020000000001000 [0x214012b0350300300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x10020000000000000000020000020000000000040000 [0xa1164022b0410480300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x10000200000000000000000800000020000000000000 [0xac00499004530d40200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000000000040000 [0xb00480200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x12000200000000000000000000000000000000000000 [0xac2a4022640100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x12000000000000000000000000000000000000000000 [0xac2a40200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x10100000000000000000000000000000000000000000 [0x2b0012900100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000000000000000 [0x2c00100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x12020000000000000000008000000000000000000000 [0x2a4a1008ac15c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000080000000000000000020 [0xb013c020140100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000000040040100 [0x78012c0120200300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000000000100800 [0xb00041402c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000002000000000000000000000000 [0xb01840200400] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000000000 [0x2d80100400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x100400000000000000002000000000000000000000000 [0x2c0a61840300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x100100000000000000000000000000000400000000080 [0xa4004b00b80201c0100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000200000000000000000000000000000000040020 [0x2c012008990140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000000104000020000000000000000000000 [0x1d06e008b01640200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100400000000000000000000000000000000000000000 [0xb02980200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100100000000000020000000000100000000000000800 [0xb01c4022904402c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x104000000000000000400000000000000000000001800 [0xb0004aa1a80c02c0400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100400000000000100002000000000000000000000000 [0x1d0012c0a61840300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100400000000000000400000000000000000000000080 [0x2c0012986a01c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x104000000000000100000000000020000000000100800 [0xaa004b01d04100c1402c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000008000020020000000004000 [0xb615c02104350380300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000400000000820 [0xb60b80202c010140100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000400000000000 [0xb60b80200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000100000 [0x2d8010500100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000080000000400000000800 [0x2d82e0084f02c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000400040000000 [0x2d82e0780300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000000020000000000000000000000000000 [0xb61c40200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000004000000000020800000000004000 [0x6e0ec022d8410380300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000002000000000000000000000000 [0xb61840200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000020000000000000020000000000000 [0xb61c4020d40100800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk03
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk03 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x400000000002002000000000000000000000000000000000 [0xbe004912140200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x4004020000000000100000000000000000000000000800 [0x2d8011d0012a8a102c0300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x4000400000000000000000000000000000000000000000 [0xb62980200400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x4000000000402000000000000000000000000000000000 [0xb60048e2140200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000400000000000000000000000000000000000 [0xb62380200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000100100000000000000000000000000000000 [0x8c004b62000200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000002000000000000000000020000000000000 [0xb6004850d40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000400100000002000000000000400000000000 [0x8e004b6200610b80400800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000400000000000000000000000000000000020 [0xb6238020140100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000200000000000040000000000000000000001000 [0x2d801264660300300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000002002000000000000000000000000000000000 [0xb6004912140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000002000000000000000000000000000000000080 [0x2d8012440101c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000200402000000040000000000000000000000000 [0x2d80126401238851980300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000200400000000000000000000000000000000000 [0x99004b62380200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x4002000000000000000000000000000000400000000000 [0xb6004a90b80200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000400000000000020000000080000000000000000000 [0x2d871008a613c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000400000000000000002000000000000000000040000 [0x2d8a6184030480100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000400000000000000000000080000000000000000000 [0xb6004a613c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4002000000000000000000000000000000000000004080 [0x2d80e008a901c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000400000000000020002000000000000000000000000 [0x1c4012d8a61840300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4002000000000000004000008000000000000000000080 [0xb6004a90046e0045701c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4002000000000000004000000000020000000000004000 [0x2a4011b8012d8410380300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4002000000000000000000008000000000000000004000 [0xa900457004b60380200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4004020000000000000000000000000000000000000000 [0xb6004aa2840200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000000000000000800 [0xbe02c0200400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x4100000800000000000000000000000000000000000000 [0xb62c00226c0100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4014000000000000000000000000000800000000040000 [0xb62b0022a83b0480300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4010000000000000020000000000000000000000000000 [0xac004b61c40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4010000000000000000000000000000000000000000000 [0xb62b00200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4100000002000000000000000000000000000000100000 [0xb6004b0244020500100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4100000000000000004000000000800000000000100000 [0x2d8b00086e004470500200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000000000000000020 [0xbe0140200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4114000000000000000000000000800000000000040000 [0xac004b611c022c0aa0480300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4110000000000000100000000000800000000000004000 [0xb01d00211c012d8ac0380300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000000000000000100 [0x2f8010200100800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x400000000000000100000000000000000000400000000000 [0x2f8800b80300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000008000000000000000000180 [0xbe004570040801c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000020000000000000 [0x2f8010d40100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000000000000040000 [0x2f8010480100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000000100000000000100000000000000000 [0x74004be1100200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000000020002000000000000400000000000 [0x2f871008610b80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x400000000000400000000000000080000000000000000000 [0xbe0048e13c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000400000000000000000000000400000000000 [0xbe0048e0b80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000002000000000008000000000000000004100 [0x2f801214570080e0200200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000000002000000000000000000000000000000004000 [0xbe004910380200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000002020000000000000040000000 [0xc000461164020780100c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x400002000000002000000000000000000000000000000100 [0xa9004be214020200100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x400000020002000000120000000000000000400000000000 [0xa1004911c4022f8740b80300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x400000001000000000000000000000000000000000001000 [0x2f89c0300300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000000200000000000000000000000000000000000000 [0x2f8012640100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000002002000000000000000000000000000004000 [0x2f885008910380200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000020000000000004000000000000000000000100000 [0x2f8012846e0500300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000020000000000000000000800100000000000000000 [0x284012f8531100300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x400000400000000100000000000000000000000000000000 [0x2f8a62000300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000100000000000000000000800100020400000000080 [0x290012f8440b80314c3501c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000100000000000000000000000000000000000100000 [0xbe004a40500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400002000000000000000000000000000000000000000000 [0x2f8012a40100800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000 [0x3000100400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x404000000000000000000000000000000000000000000000 [0x2f8012d80100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400002001000400000000000000000000000000000000000 [0xbe004a9270022380100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400002000000002000000000008000020000000000000000 [0x2a40115c012f8851040300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x404000400000000000000000000000000000000000000000 [0xbe004b62980200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x404000000002000000000000000000020800000000000000 [0x2f80124441008b60ec0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000008000000000000000000000 [0x3000115c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000080000000000000000020 [0x4f004c00140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000080000000000000000000 [0xc013c0200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000008000000000000000100800 [0xc0004570041402c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x1000000000200000000000040000000000020000000001000 [0xc019802264350300300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000002000020000000800000000000000000000 [0xc0004850047114c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000100000000000000000000000000000000 [0xc02000200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000040000000000020000000000000 [0xc0198020d40100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000040000000000000000000000000 [0xc01980200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000100000000000080000000000000000820 [0x4f02c02300800140300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000100000000000000000000400000000000 [0x300800b80300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000400000000002000000000000000000000800 [0x300610088e02c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000400000000002000000000000000000000000 [0x8e004c01840200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000400000000000000800000000000000000000 [0xc02380214c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000200000000000040000000000000000000000000 [0xc0004991980200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000000400000000000000000000000000000000000100000 [0xc0004a60500200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000001000000000000000000000000000000800000000 [0xc02700208c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000001000000000000000000000000000000000000000 [0xc02700200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000200002000000000000000000000000000000000 [0xc0004992140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000100000000100000000000000000000000000000000 [0x300a42000300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000020000000000000000000000000000000000000080 [0xa1004c001c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000100000000000000000000000000000000000000000000 [0xc02c00200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000010000000000000000000000000000020000000001000 [0x300012b0350300300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000400000000000000002000000000000400000000800 [0x29801300610b80302c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000100000000000000000000020000000000000000000000 [0xc0004b01640200800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk04
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk04 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x80000010000000000000000000000000000000000000000000 [0x31c012b00100800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x20000100000000000000000400008000000000000000000000 [0x2c06a008c515c0200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x20000000000000002000000000000000000000000000000000 [0x314012140100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x1004100000800000000000000000000000000000000000000 [0x300b62c00326c0100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1004000000000000000020000000000000000000000001000 [0x300b61c4030300100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000100400000000000000002000000000000000000000000 [0x300012c0a61840300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000100000000002000000000000080000000000000000020 [0xc02c04f00c850140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1004002000000000000020000000000000000000000004000 [0xa91c402300b60380300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1004000000800000000000000000000000000000000000000 [0xc02d80226c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000002000000000000000000000080 [0x61004c501c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000000000000000000000041000 [0xc5004120300200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1400000000000000000000000000000000000000000000000 [0x300012f80100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000402000000000000000000000000 [0x3146a1840300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000002000080000000000000041000 [0xc51844f00c120300200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20000000400000000000000000000000000000000000000000 [0xc52980200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000001000000000000000000000000000000000100000 [0x3149c0500300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000001000000000000000000000000000000000000000 [0xc52700200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000002000000000000080000000000000000020 [0x3144f008850140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000001000000000000000008000000000400000000000 [0x3149c008570b80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000001000000000000000008000000000000000000000 [0x3149c15c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000100000000000000000400000000000000000000000000 [0x314b01a80300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000010000000002000000000000000000000000000041020 [0xc5004ac0480c00c850140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000004000000000000000000000000000000000800000000 [0xaa004c508c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000100000000000000000400000000000000400000000000 [0x314012c06a0b80300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x80000000000000000000000002000000000000000000000020 [0xc7184020140100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x80000000000000000000000000000000000000000000104020 [0x31c140080e0140200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x80000000000000000000000000000000000000000000000800 [0xc702c0200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x80000000000000000000000000000000000000000000000020 [0x31c010140100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x21000004000000000000000000000000000000000000000020 [0xc5004aa004c00140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x80000000000000000000000000000000000000000000104000 [0xc7004140380200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x80000000000000000000000000000000000000000000000880 [0xb004c701c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x80000000000000000000000000000080000000000000000020 [0xc713c020140100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x80000000000000000000000000000000000020000000000000 [0x31c010d40100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x80000000000000000000000000000000000000000000104820 [0xc70500b00c0e0140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x80000000000000000000000000020080000000000000000100 [0x590044f004c70200200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x80000000000000400000000000020000000000000000104080 [0x8e004590500e00cc701c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x80000000000000000100000000020000000000000000000000 [0x80004c71640200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x80000000000000000100000000000080000000000000000000 [0x80004c713c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x80000000000000000100000000000000100000000000000000 [0xc7004801100200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x80000000000000002000000000000000000000000000104080 [0x140380231c8501c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x80000000000000002000000000000000000000000000000080 [0x31c8501c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x80000002000000000000000000000000100000000000040100 [0xc72a402110120200300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x80000002000000000000000000000000100000000000000100 [0x2a40131c440200300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x80000000400800400000000400000000000000000000000080 [0xc70049b238022986a01c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x80000002000000000100000000020000000000000000000000 [0x2000131ca91640300800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x280000000000000002000000000000000000000000000104000 [0xc931c8500c140380200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x200000000001000400000000000000000000000000000000000 [0x32401270012380100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000000000000020 [0x324010140100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x80000010000800000000000000000000000000000000000080 [0x2b00131c9b01c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x80000010000000000000000000000080000000000000001000 [0x31c4f008ac0300200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x80000010000000000000000000000000000000000000000080 [0xac004c701c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0xa0000000000000000000000000000000000000000000041020 [0x31c010480c008c50140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x81000000400000000000000000000000000000000000100000 [0xc7004c0004a60500200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000002000000000000000000000000000000020 [0xc9004850140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000008000000000000000000800 [0x3245702c0300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000000000000080 [0x3240101c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000100020000000000000000000000 [0xc90048e1a0021640100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000000000000000000000000004000 [0x32401238010380100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x200400000020000000000000000000000000000000000000800 [0xc9004be004a102c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200000010000800000000000100000000000000000000000000 [0x324ac0089b1a00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000010000000000000000000020000000000000000100000 [0x324012b0590500300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000100002000000100000000000000800000000000800 [0xa4004911d0023243b02c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000100000000000000100000000000000000000000000000 [0xc9004b01d00200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000100000000000000004400008000000000000000000000 [0x2c0011b86a008c915c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x280000000000000000000000000000000000000000000104080 [0x324010500e008c701c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x280000000000000000000000000000000000000000000000080 [0xc9004c701c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x201000000000000000000000400000000000000000000000000 [0x324c01a80300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x280000000000000000000000000000000000020000000000020 [0x324c7008350140200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x4000000000000000100100000000000000000000000800000000 [0x8c004ce2000208c0100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000000000000080 [0xce01c0200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x280000000400000400000000100000000000000000000000000 [0xc931c022988e1a00300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x280000000000000400000000000020000000000000000004000 [0x324c70088e004590380200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x280000000000000400000000000000000000000000000000000 [0xc931c022380100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x281000000000000000000000000000000000000000000004000 [0x324c7008c00380200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x280000010400000000000000100000000000000000000000080 [0xc7004c92b0022986801c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000008000000000400000000000 [0x338570b80300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000008000000000000000000000 [0xce15c0200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000400000000000 [0xce0b80200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000020800000000000000000000 [0x59004ce14c0200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x4000000000400000000000000000000000000000000000000000 [0xce2980200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000020000000000000000000800000000000000000000 [0xa1004ce14c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000020000000000000000000000000000000040000000 [0xce004a10780200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000001000000000000000000000000000000000004000 [0xce270020380100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000100000000000000000000000000000000800000000 [0xce2900208c0100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000020000000000000000008000000000000000004000 [0x33857008a10380200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000002000000000000100000000000000000000000000000 [0xa9004ce1d00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000002000000000000000000000000000000000040000000 [0xce004a90780200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000002000000000000000000000000000000000000000000 [0x338012a40100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000002100000000100000000000000000000000000000000 [0x2a401338a42000300800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk05
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk05 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x44200004000001000000000000000000000000000000000000000 [0xc92d802348ce2700300800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x40000000000001000000000000000000000000000000000000820 [0x3480b0089c0140200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x4020000000400000000000000000000000000000000000000000 [0x338c52980300400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x4000004000000000400000000000000000000000000000000020 [0x338b6238030140100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000004000000000000000000000000000000000000000000000 [0xce2d80200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000100000000000000000000008000000000400000000080 [0xb00b8023385701c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000010000000000000000000008000000000400000000000 [0x2b001338570b80300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000004000000000000000000000000000000000400000000020 [0x338b60b8030140100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000004000000000000000000000000000000000000000000020 [0xce2d8020140100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4001000010000000000000000000000000000000000000000000 [0xc0004ce2b00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4001000002020000000000000000000000000000400000004000 [0xce004a90b802300a10380300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000400000000000000000000000000000000000000000000000 [0xce2f80200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4020000000000000000000000402000000000000000000000000 [0x338013146a1840300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4020000000000000000000000000000000000000000000000080 [0x338c501c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000008000000000400000000080 [0xd20042e0045701c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000040000 [0x348010480100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000004000 [0xd20380200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4200000000000200000000000000000000000000000000004100 [0x33801324990080e0200200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000800000000000000000800 [0xd20045302c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000041000 [0xd2004120300200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000002000000002000000000000000000000000 [0x85004d21840200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000002000000000000000000000020 [0xd2184020140100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000002000000000000000000000000 [0xd21840200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000001000000000000000000000000000000000000000 [0xd22700200400] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x40080000000000000000000000000000000000000000000004080 [0x3480e008c701c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40000000100000000000000000000008000000000000000000800 [0x2c0013485702c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000004021000000000000000000000000000000800000000 [0x2a8013489c008a108c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000004020000000000000000000000000000000000000000 [0xd2004aa2840200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000004000000000000000000000000000000000800000020 [0x348aa008230140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000100000000000000000000000000000000000000040000 [0xd2004b00480200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000010000000000000000000000000000000000000041020 [0x348010480c008ac0140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40020000000000000000000000000000000000000000800000000 [0xd2004c508c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40001000000001000000000000000000000000000000000000000 [0xd2004c02700200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000004000000000000000000000000000000000000000004000 [0x348b60380300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40020000000000000000000000000000080000000000000000080 [0x348013144f01c0300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40200000000000200400000000000000000000000000000000020 [0x348c90088e004990140200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000000000000000100800 [0x348c90081402c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40080000010000000000000000000000000000000000000000080 [0x348ac008c701c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40080000000000000002000000000000000000000000000000020 [0xd2004c7004850140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40200000000000000002000000000000000000020000000100080 [0xd232402050012143501c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000000020000000000000 [0xd2004c90d40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40280000000001000000000000000000000000000000000004820 [0x3489c008c931c0b00c0e0140200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40200000004000000000000000400000000000000000000000000 [0x34801324aa1a80300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40200000000001000002000000000000000000020000000000000 [0xd227002324850d40300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x44000000000000200000000000000000000000000000000000100 [0x26401348ce0200300800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x400000000010000000000000000000008080000000000000100000 [0x5713c02358ac0500300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000020000000000000000000000000000400a0 [0xd604802214070140300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000000100000000000000000 [0xd61100200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000000000000000000100000 [0xd60500200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000000000000000000004000 [0xd60380200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000000000000000000000080 [0x3580101c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000000020000000000004000 [0x358410380300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000000020000000000000000 [0xd61040200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000100000000800000800000000000080 [0x358011d03b0085301c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000080000000000000001080 [0xd60044f0040c01c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000000000000000000000000100000400000000800 [0x3582e0084402c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000000002000000000000000000000000000040000 [0x85004d60480200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x400000000000100000000000000000000000000000000000000000 [0xd62900200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x400000000000000200000000000000000080000000000000100000 [0x990044f004d60500200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000002000000000000000800000000000000000000 [0x91004d614c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000000002000000000000080000000000000040000 [0x358850084f0480200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000000800000000000000000000000000000000000080 [0xd60049b01c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000200000000004000000000000000000000100000 [0xd6004990046e0500200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x400000000000100200000000000002008000000000000000100000 [0x610049915c02358a40500300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000000000100000000100000000000000000000000000000080 [0x358a42000301c0100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000100000000000000000000000100000000000000080 [0x358a41100301c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000000002000000000000004000000000000000000000000000 [0x358012a4011b80100c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x4000a0000000000000000000000000000000000000000000001000 [0x31cc5008d60300200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x400000400100020002000000000000000000000820000000000000 [0xbe004d6244022c03b008a10d40201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x400000000100000002000000000000000000100000000000000800 [0xd62c09100c4402c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000000100000000000000000000008000000000000000001800 [0xd62c00215c0c02c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000010000000000000000002000000000000000000000020 [0x35861008ac0140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400000400000000200000000000000000000000000000000000000 [0xd62f8022640100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000100020000000000020000000000100000000000000000 [0x358012c071008a11100200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x400080000000000000000000000002000000000000000000001000 [0x31c61008d60300200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400001000000100000000000000000008000000000000000100000 [0x3000115c01358a40500300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400001000000000000000000000000000000000000000040100000 [0x358c00081e0500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x400080000000000000002000000000000000000000000000000000 [0xd6004c72140200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x440000000010000000000000000000000000000000000000000000 [0x358d22b00300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x440000000000000000000000000000000000000000000000040000 [0xd2004d60480200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x404000000002000000000000000000020800000000000000000000 [0x358012a459008ce14c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400200000000000000000000000400000800000000000000040000 [0xd614c023246a0480300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x440000000000000000000000004000000000000000000000000000 [0xd6348021b80100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x440000000000000000000000000400000800000000000000000000 [0xd20046a004d614c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000000000000020 [0x364010140100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4400a0000000000000000000000000000000000000000000000000 [0x358d2008c73140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x440020000010000000000000000000000080000000000000000080 [0x358d22b0033144f01c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000008000000000000000000080 [0xd90045701c0200800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk06
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk06 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000400000800000000000000040800 [0xda1a81200c5302c0200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x2000000400100000000000000000000000080000000000000000000 [0xd9004be004b013c0200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x2000000000002000000000000020000000000000000000000000000 [0x364a91c40300400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000020000000000000000000000000000000000000800 [0x364a102c0300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000200000000000000000000000000000000000000 [0x364012640100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000002000000000000000000000000000000000000 [0xd92440200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000020000000000000000000000000080 [0x3647101c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000000000000400000000000000000000000000 [0x3649c1a80300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000200002000000000000000000000000000040020 [0x3640104801264850140300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000400000000000000000000000000000000000000000 [0xd92980200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000100002000000020000000000100000000000000000 [0xd92447100ca41100200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000100000000000100000000000000820000000000000 [0xd9004a40043b004740d40201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000400000000000000002000000000000000000000000 [0x364a61840300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000400000000000000000000000000000000000000080 [0x364a601c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000100000000000000000000000000000000400000000080 [0x2c02e008d901c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000012001000000000000000000000000000000000000000 [0x364012b0a92700300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000010020000000000000000000000000000000040000000 [0xd9004ac004a10780200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000010001000000000020000000000000000000000000000 [0x2b0013649c1c40300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000100000000000000000000000000000000400000000000 [0x364b00b80300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000100000000000000000000000000000000000000000000 [0xd92c00200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000100400000000000000002008000000000400000000000 [0x364b029861010570b80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000100020000000000000000000000100800000000000000 [0xd92c002284440ec0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000100000000000000100000000000000000400000000080 [0xb01d02e00cd901c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000400000020002000000100000000000100020000000000000 [0xbe004d92440228444008740d40201000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000002000000000000000000000000000000000 [0xd9004d22140200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2004000000000001000000000000000000000000000000040004000 [0x364013389c0081e0380200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000020000000001000000000000000000000000000000000000000 [0x364c52700300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000001000100000200000000000000000000000000000000000000 [0x364c02c0032640100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000001000000000000000000000000008000000000400000000000 [0x364c0008570b80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000200000000020000000000000000000000100020000000000000 [0x3240111001364a10d40300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000200000000000002000000000000000000100000000000000080 [0x3249100844004d901c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2004000004000021000000000000000000000000000000000000000 [0x2d801364a1008ce2700200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2004000000012000000000000000000000000000000000000000000 [0xd9004ce004ac2a40200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2004000000000001000000000000402000000000000000000000000 [0xce270023646a1840300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2004020000000001000000000000402000000000000000000000000 [0x3389c008d93146a1840400800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000000000000040000 [0xda0480200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2400000000100020000000000000000000800000000400000000800 [0x28401358b00b8033645302c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2400000000000000000000000020000000000000000000000000000 [0xd6004d91c40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2040000000000000200000000000000000000000000000000000020 [0xd9004d2004990140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000000000000000020 [0x368010140100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2400000000100100000000000000000000000000020400000000800 [0x36435008d62c02e00ca402c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000800000000000000 [0xda0ec0200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000020000000004000 [0xda004350380200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000000400000000000 [0x368010b80100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000800000000000000001000 [0x3680114c010300100c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x4000000000004000000000000000400000000000000000000000000 [0xda004aa1a80200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x4000000000000020000000000000000000000000020400000000000 [0xda004a10d4020b80100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x4000000000000000002100100100000000800000000000000000000 [0xda00491200022307414c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000100000000000080000000000000000000 [0xda2000213c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000020000000000000000000000000020 [0xda004710140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000004000000000000000000000000000 [0x368011b80100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000002000000000000000000000000000100020 [0x36814008850140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000002000000000000000000000000000000000 [0xda2140200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000020000000000000000000000000000000000000000 [0xda2840200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000001000000000000000000000000000000000104080 [0xda0500e00c9c01c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000001000000000000000000000000000000000100800 [0x3689c0081402c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000020000000000000000000000000000400000000080 [0xda284020b80101c0100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000020000000000000000000000000000000000001000 [0xda284020300100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x4000000000000100000000000000000000000000000000000000000 [0xda2900200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000020000000000020000020000000000000040000020 [0x368011c401164012841e0140301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000020000000000020000000800000000400000000000 [0x3680128471008530b80200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000020000000000020000000000000000000000000000 [0xda004a11c40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000020002000000000000000000000020000000000000 [0xda00491004a10d40200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000020000000000100000000000100820000000000800 [0x368011d035008a11103b02c0400c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000002000000000000000000020000000000000000000000 [0xda004a91640200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000002000000000000000000000000000000000000040000 [0xa9004da0480200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000120000000000020000000000000800000000000000 [0xa41c402368a10ec0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000002020000000000004002000000000000000000000000 [0x368012846e008a91840200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x4000000404000400000400000000000000000000000000000000800 [0xbe004da2d8a600c8e02c0200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x4000000004000000000000000020000000000000000000000000020 [0x368b6008710140200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000100100000000000000000000000000000000000000000 [0xb0004da2900200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000100000000100000000000000800000000000000000000 [0x368b00088c14c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000010120000000000000000000000000000000000000000 [0x2b001368a42840300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000104000000000000004000000800000000000000001000 [0x368b00086e00453004aa0300201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000100120000000000000000000800000000400000000000 [0xb0004da290a100c530b80200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000400000000002000000120000000800000000400000000000 [0x3680124471008be1d0530b80400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000400000000000000000020000000000000000400000000800 [0x368010b8012f87102c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000400000000000000000000000000000000000000000000000 [0xda2f80200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000400000400000000000000002000000000000000000000000 [0x368be008a61840200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x4000200000000000000002000000000000000000000000000000080 [0xda004c90048501c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000001000000000000000000000002000000000000400000000000 [0x36801300610b80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000001000000000000000000000000000000000000400000000020 [0xda0042e004c00140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000001000000000000000000000000000000000000000000000800 [0x368013000102c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000200000000000000000000000000000000000020000000000880 [0x368013240b0083501c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000080000000000000000000000000000000100000000000000100 [0x3680131c440200300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4004000000000020000000000000000000000000000400000000000 [0x368a1008ce0b80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4004000000000020000000000000000000000000000000000001020 [0x368013380c008a10140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000200400100000002000000000000000000000000000000000000 [0xda2f802324b02440300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4004000000000020000000000020000000000000000000000000000 [0xda004ce004a11c40200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk07
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk07 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x100000000004000000000000000000000000000000000000040000000 [0x380b60780300400] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000008000000000000000000100 [0x57004e00200200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x4400200000000000000000000000000000000100820400000000000 [0x368d6008c90d4021103b0b80300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x4400000000000000000000000004000008000000000000000000000 [0xd60046e004da15c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40400000000000010000000000000000000000000000000000000a0 [0x3680134801270070140300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4040000000000000000000000000000000000000000000000041000 [0xda004d2004120300200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4040000000000000000000000000000000000000000000000000800 [0xda004d202c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4400000000000000000000000004000000000000000000000000000 [0xda358021b80100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4040200000000000000000000000000000000000000000000000800 [0x36801348c902c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4400000000000020000000000100000000000000000000000000080 [0xd6004da284021d00101c0101000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4400000000000020000000000000000000080000000000000100000 [0x3580113c01368a10500300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4400000000000000000000000004002000000000000000000000000 [0xda0046e004d61840200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4400000400002100000000000000000000000000000000000000000 [0x2f8012a401368d62900300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4400000000002000200000000000000000000000000000000100000 [0x2a40126401368d60500300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000000000000000000000000100 [0xe00200200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x6000000400000000002000000100000000000000800000000000800 [0x368d9008911d0022f83b02c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4400200400000100000000000000000000000000800000000000080 [0x368d6290033243b008be01c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4400200000100000000000000000000000800000000000000000800 [0x368d62c0033245302c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000000000000000000000000000 [0x3800100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x6000000400000100002000000000000000000000000000000000000 [0x2f801368a4008d92440200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000000000000000400000000080 [0xe00b80201c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000000000000000400000000000 [0xe00b80200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000000000000000000000000800 [0x3800102c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000000000000800000000000140000 [0x38047050030480100800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x100000000000000100800000000000100000000000000000800000020 [0x380a40089b1a0230140400800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x100000000000000001000000000000000000000000000000000000000 [0x380012700100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000100000000000020800000000140000 [0xe0104021d0140083b0480200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000004000000000020800000000104000 [0xe0104020ec011b8140380300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000002000080000000000000001000 [0x1844f008e00300200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000000800000000000100000000000000000800000000 [0x3800126c6808c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000000000800000000000000020000000000000000040100 [0x380011640126c120200300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x100000000000000100000000000000000000000020000000800000000 [0x380a40084108c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000100000000000000000000000020000000000000000 [0x380a41040300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000000020000000000104000000000000800000000100000 [0x380a1008741b83b0500400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000100000000000000100000000000000000800000020 [0xe0290021a0230140300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x100000000000100000000000000100000000000000000000000000000 [0xe0004b01d00200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x100000000000002000000000000000000000000000000000000000000 [0xe02a40200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000000400800000000000002000000000000000000000000 [0x3809b008a61840200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000000400000000000100000000000000000000000000000 [0xe0004a61d00200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000100000000000000000002000000000000000040000100 [0x38001184012c01e0200300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000004000000000000000000000000000000000000001000 [0x380aa0300300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x100000000000100400000000000000000000000000000000000000000 [0xe0004b02980200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000100100000000000020000000000100000000000000880 [0xe0004b0004a41100b00c7101c0201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000000100020000000000100000000000000800000000000800 [0xe0004b01d0022843b02c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000000000104000000000000000000000000820000000000000800 [0xe011c022c041008aa02c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x104000000000000000000000000000000000000000000000000100000 [0x380da0500300400] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x100004000000000000000000000000000000000000000000000000000 [0x380013380100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x100000000400000000000000000100000000000000000000000000000 [0xe0004be1d00200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x100000000004010000000000000000000000000000000000000100000 [0x2d801380ac0500300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000000004004000000000000004000000000000000000000000000 [0x380b6008aa1b80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000004000000000000000000002020000000000000040000000 [0x6116402380b60780300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000000400000000000000000000000000000000000000000001000 [0x380be0300300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000004100000000000000100000020000000000000000040000 [0x380b60087400459004b00480201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x100000020000000001000000000000000000000000000000000000000 [0xe0004c52700200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100000001000100000800000000000000020000000000000040000000 [0x380013000126c59008b00780201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000001000000000800000000000000000000000000000000000100 [0x300013809b0200300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100000200400000000000000000000000000800000000400000000000 [0x38001324012f8530b80300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x100400200000000000002000000000000000000100800400000000000 [0x380d6008c9244021103b0b80300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x100400000000000000002000000000000000000000000000000000020 [0x380d6008910140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x100400000000000000002000000000000000000000000000000000000 [0x380d62440300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100004000000004000000000000000000000000000000000000000000 [0xe0004ce2a80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x100400000000000100002000000000000000000000000000000000000 [0x29001380d62440300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100400000000000000802000000000000000000020000000000004000 [0x3809b008d6244410380400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x102000000400000000000000000000000000000000000000000000800 [0xe0004d9004be02c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x102000000000000000000000000000000000800000800000000000000 [0xe0004d914c020ec0100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100400200400000000000000000100000000000100800000000000000 [0xe035802324011d0012f8440ec0301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x102000000400100000000000000000000000000100020000000000000 [0xe0004be11002364b00d40300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000020080000000000000000000 [0x59004e513c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x106000000000000020000000000000000000000000020000000000080 [0x380da284033643501c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x104000200000000000000000000000000000000000020000000000000 [0x380da008c90d40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x104000000000000100000000000020000000000100800000000000000 [0xda004e02907100c440ec0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x104000000000000000002000000020000000800000800000000000800 [0xda004e0244021c4530083b02c0201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x104400000000100020000000000120000000000000800000000000000 [0xda35802380a11c4032c0740ec0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x104400000000000000000000000020000000000000020000000000080 [0xda35802380710083501c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000080100000000000000000 [0xe513c021100100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000000400800000000 [0xe50b80208c0100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x106400000000000000002000000020000000000000000000000000000 [0x380da35803364911c40300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000020000000000000000040100 [0x16401394120200300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000020000000000000000008000000000000000000000 [0xa1004e515c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000100000000000000800800000000000000000 [0x394012305311c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000100000000000000100000000000000000 [0xe5004801100200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000100000000000000000000000000040100 [0x20001394120200300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000200000000000000000000000000000008000000a0 [0xa108c02394070140300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000020000000000000000000000000000000000000000 [0xe52840200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000000000000000000000000000000000800000080 [0xaa00423004e501c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000002000000000000000000020000100000000000000000 [0xe5004a9004591100200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000002000000000000000000000000000000000000000100 [0xa9004e50200200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000004001000000000000000000000000000000000000000 [0x394012a8012700100c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk08
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk08 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x8004000000000000000000000000000000000800000000000000001020 [0xda00453004e7030020140101000] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000800400000000000000000000000000000100080 [0x8e0500239c9b01c0300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x2000000080000002000000000000000000000000000000000000000000 [0xe5004c72a40200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000000020000000001000000000000000000000000000000000000000 [0xe5004c52700200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000001000000000000000000000000000000000000400000000000 [0x394c00b80300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000100000000100000100000000000000000000000000000 [0x394012c08c1d00300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000100000000000100000000000000820000000000000000 [0xe5004b000447004801040201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000020000000000000000000000000000000000000000800000000 [0xe5004c508c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000001000000000000000000000000008000000000400000000000 [0x30001394570b80300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000021000004000000000000000000000000000000000000000080 [0x314012a801394c001c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000020000004001000000000000000000000000000000000000000 [0xe5004aa004c52700200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000020000004000000000000000000008000000000000000000020 [0xaa15c02394c50140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000080000000000000000100000000000000100000000000000100 [0x394012000131c440200300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000080000000000000000000000000000080100000000000000000 [0x3944f008c71100200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000000000000000000000 [0x39c0100400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2004000000000004020000000000000000000000000000000000000020 [0x368012a801394a10140300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2004000000000000000000000000000000020000000000000000000000 [0xda004e51640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000040000000000000000000000000000000000000000400800000080 [0xd20042e00423004e501c0201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2004000020000004020000000000000000000000000000000000000000 [0x36801394c5008aa2840200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2004000000004000000002100000100000000000020000000000000000 [0x368b6008e524402230741040300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000020000000000000000000000000020 [0xe7004710140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000020000000000000000000000 [0xe71640200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000800000000400040000000 [0x39c530082e0780200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000100000000080000000000000000000 [0x39c011d00113c0100c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x8000000080000000000000400000000000000000000000000000104000 [0x39cc70088e004140380200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000000010400000000000000100000000000000000000000080 [0x39c012b0012986801c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000004000000000000000000000080000000000000000000 [0xe72a80213c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000020000000000000000000000000000000040000000 [0xe7004a10780200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000001000000000100000000000000000000000000000 [0xe70049c1d00200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000010400000000000000000000000000000000000004000 [0x39c012b0a60380300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000010000000000000000100000000000000000000000000 [0x39c012b0011a00100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000001000000000800000000000400000000000000000000100000 [0x3000139c9b0086a0500200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000400000001000400000000000000000000000000000000000 [0x39cbe270032380100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000004000000000000000020000000000000000000000000000 [0xe7004b61c40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000001000000000800000000000400020000000000000000000000 [0xc01a80239c9b1640300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8000000201000000000000000000000500020000000000000000000000 [0xc91a80230068008e71640200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000080000010000000000000000100000000000000000000000000 [0xe7004ac004c71a00200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000080000010000000000000000000020000000000000000000080 [0xac1640239cc701c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000080000000000000400000000400020000000000000000000080 [0x8e004e71640231c6a01c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000200000000400800000000000100020000000000000000004000 [0x39cc9008a61a00226c590380300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000200000000000000000000000500000000000000000000000000 [0xe7004c91a8021a00100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000004000004000020000000000000000000000000000000000000000 [0xe7004ce2d8022840100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000004000000004001000000000000002000000000000000000000000 [0x2a8013389c008e71840200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000004000000000000000000000000000000000000000000000001000 [0x39cce0300300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000004000400000000000000000100000000000000000000000001000 [0x74004e7338be0300400800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x40000000000000000001000000000000000000000000000000000000000 [0xea2700200400] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000400000000020 [0x2e004ea0140200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000000001000 [0x3a8010300100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8100000000000004000000400000000002000000000000000000000000 [0xe02a88e00ce71840200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8100000000000004000000400000000000000000000000000000000000 [0x39c01380aa2380300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8100000000000000001000000000000000000080000000000000000000 [0xe7004e00049c13c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000000000020 [0xea0140200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000000000000 [0x3a80100400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000800000020 [0x3a8230140300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000000040000 [0xea0480200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000000004000 [0xea0380200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000400000000000 [0x3a8010b80100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000800004000 [0x3a8230380300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000002000000000000000000000100 [0x61004ea0200200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000008000000000000000100100 [0x5700414004ea0200200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000800000000000000000020 [0x53004ea0140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000080000000000000040000 [0xea0044f0480200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000002000000000000000000000000 [0x3a8011840100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000008000000000000800000080 [0x8c013a85701c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000100000000020000000000000000000000 [0x3a801200011640100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000020000020000000000000040000000 [0x7100459004ea0780200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000002000000000000000000040100 [0x184013a8120200300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000800000000000000000000000000000000000000 [0xea26c0200400] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x40000000000004000000000000000000000020000000000000040000000 [0x164013a8b60780300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000000010000000002000000002000000000000000000040000 [0x21401184013a8ac0480300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000400000000000000000000000000000000000000000 [0x3a8012980100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000100002000000000000000000000000000800004020 [0x3a8a40089108c0e0140400800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000100002000000000000000000000000000800004000 [0xea29002244230380300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000004020000000000000000000000000000000000000080 [0x2a8a1008ea01c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000002021000000000000000008000000000000000000000 [0xa9284023a89c15c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000100000000000000100000000000000000000000000000 [0xea004b01d00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000100000000000000000000000000000000000000000000 [0xea2c00200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000010020000000000000000000000000000400000000000 [0xea2b002284010b80100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000004000000000000000000000000000000000400000000000 [0xea004b60b80200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40000000001000000000000000000000002020000000000000000000000 [0x3a8c0008611640200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000400000400000100000000000020000000800000800000000 [0xea004be0048c1643b00ca608c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000004000400800000000100000000000000000000040000000 [0xb6004ea26c02298740780300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000004000020000000000000000000000000000000040000000 [0x3a8b6008a10780200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000001000000000000000000000000000000000000000000000000 [0xea3000200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000400000500000000000000000000000000000000800000000 [0x2f8013a8a4008a608c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000020000000000000000000000000000000000000000000000020 [0xea004c50140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000001004000000000000000000000000000000000000040000000 [0x300013a8b60780300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000001000000001000000000000000000000000000000000004000 [0x270013a8c00380300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000020000000000000000000000002000080000000000000041000 [0xea004c51844f00c120300200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk09
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk09 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000080000000000000000020 [0x3b40113c010140100c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x40002004001000000020000000000000000000000000000000000000000 [0xea33802364c02840300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x40000040000000010000000000000000000000000000000000000000000 [0x3a8d22b00300400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40000004000004000000000000000020000000000000000000000000000 [0x3a8ce008b61c40200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000080000000000000002000000002000000000000000000000080 [0x3a8011840131c8501c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000080000000000000000000000000000080000000000000000080 [0x3a80131c4f01c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000021000000001000000000000000000000000800000000000800 [0xc5004ea3009c00c3b02c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000004000000000000000000000000000000000000000000000000000 [0xea3380200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000a0000010000000000000000000000000000000000000000000 [0xea004c7004c52b00200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000040000000000000000000000000000000000000000000000000000 [0xea3480200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000004000004000020000000000020000000000000000400040000000 [0x3a8ce008a11c4022d82e0780300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000004000004000020000000000000000020000000000000000001000 [0xea2d80228459008ce0300200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000040000000000000200000000000000000080000000000000000000 [0x3a899008d213c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000040000000000000000000000000000000000000000400800000020 [0x348010b8013a8230140300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40002000000000010000000000000000000000000000000000040004000 [0x364012b0013a81e0380300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000040021000004001000000000000000000000000000000800000020 [0xd22a8023a8c027003314230140300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400000400200000000000000000000000000000000000000000000000a0 [0xea34802314070140300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000040001000000000000000000000000000080000000000000000020 [0xd213c023a8c00140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40002000000000000000000002000000000000080000000000000000000 [0xea004d92140213c0100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40002000000000000000000000000020000008000000000000040004000 [0xd90047115c023a81e0380300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40002000001000000000200000000000000000000000000000000000020 [0xd9300023a8990140300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40002000000400000000000002000000000000000000000000000040000 [0x364012f885008ea0480200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40002000000004000000000000000000000000000000000000000000000 [0xd9004ea2d80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40002004000000000000000000000000000000000000000000000000000 [0xd9004ea3380200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x40100400000000000000800000000000000000000000000000000000020 [0xe0358023a89b0140300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x400040000200000040000000000000000000000000000000000000000a0 [0xda004ea2a802314070140300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40004000000000000021000000000000000000000000000000000000000 [0x284013a8da2700300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40004000000000000000000000000000000000000000000000800000000 [0x3a8da08c0300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40004000000000000000000000000000000000000000000000000000000 [0xea3680200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40004000020000000020000000000000000000000000000400000000000 [0xea004c5004da284020b80101000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40004000020000000000000000000000000000000000000000000000000 [0xea368023140100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40100000000000000100000000000000000000000020000000000000000 [0x3a801380a41040300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40100000000000000000800000000000000000000000000000000000000 [0x3a8e026c0300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40100000000000000000000000000000000000000000000000000000000 [0xea3800200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40100000000004000000000000000000002020000000000000000000000 [0xea380b600c611640200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x48004000000000000000000000000000000000000000000000040000000 [0x39cda008ea0780200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x42004040000000000000000000000000000000000000000000800000000 [0xe5348023a8da08c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x42000040000000000021000000000000000000000000000000000000000 [0xe5284023a8d22700300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40104000020000000000000000000000000000000000000000000000000 [0x3a8e0368033140100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x48000000000004000000000000000000000020000000000400000000000 [0x39c013a8b6008590b80200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x48000000000000000000000000000020000000000000000400000000000 [0xea004e71c4020b80100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000000000000000000000100 [0x3b4010200100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000000000000000000000020 [0x3b4010140100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x48004000000004000000000000000000000020000000000000000000000 [0xea368b600ce71640200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000000000000400000000000 [0xed0b80200400] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x200000000000000100401000000000000002000000000000000000000000 [0x3b401270012c0a61840300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x200000000000000004000000000000000000000000000000000000104800 [0x3b4012a8010500e02c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000200000000000000008000000000000000000000 [0x3b49915c0300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000402000000000000000000000000 [0x3b46a1840300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000400000000000000400000000000 [0x3b46a0b80300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000002008000000000000000000000 [0x61004ed15c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000200000000000000000000000000000000000000 [0xed2640200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000004002000000000000000000100000 [0x3b4610086e0500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000000401000000000000000008000000000000000000000 [0x3b4012989c15c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000200002000000000000000000000000000000000 [0x3b4992140300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000200000000000002000000000000000000000000 [0x3b4991840300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000002020200000000000000008000000000000000000000 [0xa9284023b49915c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000002000000000000004000000000000000000000000000 [0xed2a4021b80100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x200000000000000012000000000000004002000000000000000000000000 [0x3b4011b8012b0a91840300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000010000000000000000000000080000000000000100000 [0xed0044f004ac0500200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000010000000000000000000000000000000000000004000 [0xed004ac0380200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000004020000000000000000020000000800000000000000 [0xed004aa284590ec0400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000010020000000000004000000000000000000000100000 [0x3b4012b0012846e0500300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000010000000000000100000020000020000000000100800 [0x3b45900874104022b01402c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000100000000000000000000020000800000000000000000 [0x2c0013b45911c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000100000000000000000000000000800000000000004000 [0xb0004ed11c020380100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000100000000000000000000000000000000000000000000 [0xed2c00200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000100000000000000004000000000000800000000000000 [0x3b4b00086e0ec0200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x200000400000000000020200000000000000000000000000000000000000 [0x358013b4a12640300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x200000000200000000001200000000000000000000000000000000004000 [0xed004c90049c004990380201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000400000000000000000000000000000000000000000000000 [0xed2f80200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000004000000000000000104000000000000000000000000800 [0x3b4b6008740046e02c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000004000000000000000000000000000000000000000000000 [0xed2d80200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000200000000000000000000000000000000000000000000000000 [0x3b4013240100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000001000100000000002000000000000000000000000000000000 [0x300013b4b02140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000040000000100000200000000000000000000000000000000040000 [0xd2264023b4b00480300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000040000000000000200000000000000000000000000000000004000 [0x3b401348990380300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000004020000000400000000000000400000000000000000000000080 [0x3b4ce008c52986a01c0400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000044000000000000000000000000000000000000000000000004100 [0xed338023480e0200300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x200004000000400000000000000000000000000080000000000000000000 [0x3b4da008be13c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200002000000000100401000000000000002000000000000000000000000 [0xed0049c004d92c0a61840400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200002000000000100001000000000000000000000000000000000000000 [0x3b4b0008d92700200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200002000000000100000000000000000000000000000000000000000000 [0x3b4d92c00300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200002000020000000000000000000000000000000000000000000000000 [0xed004d93140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200002000000400000000000000000000000000000000000000000040000 [0xd9004be004ed0480200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200100000000004004000000000000000000020000000000000000000000 [0xed380b600caa1640200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200100000000000010000000000000004000000000820000000000000000 [0x6e004ed11c02380ac1040300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200100000000000000000000000000000000020000000000000000040800 [0xe000459004ed0480202c0101000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x240000000000000000000000000000000000000000000000000000000000 [0x3b4013a80100800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk10
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk10 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x2000000000000004100000800000000000000000000000000000000000000 [0xf1004b62c00226c0100c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000800000000000000000000000000000040040000 [0x3c41e0089b0480200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000002000000000000000000000000000000080 [0x3c48501c0300400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000008000000000000000000000 [0x3c40115c0100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000000000000000000020 [0x3c4010140100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000000000000000000000 [0x3c40100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x240000000000000100000000000000000000000000000000000000000020 [0x3b4b0008ea0140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000000820000000004100 [0xec010d4013c40e0200300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000000000000000000000000000000000010a0 [0xf10040c004070140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000004400000000000000000000000800 [0x3c4011b86a02c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000004000000000000000000000001000 [0xf11b8020300100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000008000000800000000000100 [0x15c013c43b0200300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000002000000000000000000000000000000020 [0xf1004850140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000100002020000000000000000000000 [0xf100474004611640200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000400000000000000000000000000000000100 [0x8e004f10200200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000002000000002000080000000000000000000 [0x3c4850086113c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000002000000000008000000000000000004180 [0x8515c02038013c40801c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000002000000000000000020000000000000100 [0x21441008f10200200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000100000000000000000000000000040100000 [0x230013c41e0500300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000002000004000000000020000000000000000 [0x1b8013c4851040300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000002000100100000000000000000000000000000 [0xf100480004911d00200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000002000000004000000000000800000000004000 [0x244010ec013c46e0380300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000400000000000000000000000000000004100 [0x238013c40e0200300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000200000000000000000000000000000000000020 [0xf1004990140200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000000000000000004000000000000020000000000080 [0x2d8011b8013c43501c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000100000000000000000000000000000000000000040000 [0xf1004b00480200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000002000002002000000000000000000000000000000000 [0x3c4a9008912140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000002000000000000004000000000020000000000000100 [0x1b8012a441008f10200200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000800000000100000020000000000000000000100 [0xf100474004590049b0200201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000010000000000000000002000000000000000000000000 [0xf1004ac1840200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000004000000000000000000000000000000000000040000 [0xf1004aa0480200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000000000000000000000000000000000000000000100 [0xb6004f10200200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000104000000000000000400000000000000000000001000 [0x3c4012c0012a86a0300300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000100400000000000000002000000000000000000000100 [0x3c401184012c0a60200300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000000000000000000000000000000000000000040000 [0x3c4012d8010480100c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000001000000000000000000000000000000000000100 [0xb60049c004f10200200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000000002000000000000000000000000000000000000 [0x3c4012d8012440100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000000000000000100000000000000000000000000100 [0xb600474004f10200200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000000000000000100000000000000000000000000000 [0x3c4012d8011d00100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000000800000000000002000000000000000000000100 [0x3c4012d8610089b0200200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000000002000000000000008000000000000000000100 [0x3c4012d857008910200200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000004002000000000000004000000000000020000000000100 [0x2d8012a4011b835008f10200201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000004002000000000000000000000000000000000000000000 [0xb6004f12a40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000004000400000000000000000000000000000000000040000 [0xf1004b6298020480100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000004100000000100000000000000800000000000000000000 [0x3c4012c0012d88c14c0300c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x2000000040200000004000000000000004000000000000000000000000800 [0x3c4d2008c92a86e02c0400800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x2000000000001000100000800000000000000000000000000000000000000 [0xf1004c02c00226c0100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000400002000000000000000000000000000800000000000000 [0x2f8013c4a90ec0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000400000000000000000004000008000000000000000004000 [0x2f80115c013c46e0380300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000400000000000000000000000000000000020000000000000 [0xbe004f10d40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000400000000000000000000000000000000000000000000000 [0xf12f80200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000400000100000000000000000000800000000000000000000 [0x3c4be008a414c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000400000000002002000004000000000000020000000000100 [0x2f8013c4851b835010910200200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000001000000000000000000000000000000000000000000000100 [0xc0004f10200200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000404002000000002000000000000000000800000000000080 [0x2d8012a43b008f12f88501c0400c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000400002000002000000000000000000020800000000004000 [0x2f8013c4a90ec03244410380300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000001000000400000000000100000000000000000000000000000 [0xf1004c0004a61d00200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000001000000000000000000100002000000000000000040000000 [0x3c40130061008740780200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000000004000000000000200000000000000000000000000000000004000 [0xf1004ce004990380200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000a0000000000000000000000002000000000000000000001000 [0x3c40131cc5184030300100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000020000010000000000000000000000080000000000000001000 [0xf13144f00cac0300200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000020000000000000000000000000000000000000000000040080 [0x48013c4c501c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000004000000000000000400000000000000000000000000000000020 [0xf1004ce238020140100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000200000000000000000000000400000000000000000000001000 [0xf1004c90046a0300200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000040000000000000000000000000000000000000000000000000000 [0xf13480200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000004000004000000000000000000000000000000000000000000020 [0xf1004ce2d8020140100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000004000000000001200000000000000000000000000000000004100 [0xce0049c264023c40e0200300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000040200000000001000000000000000000000000000000000004020 [0x3c401324013489c0080e0140201000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x2000004000000000000000002100000000000000000800000000000100000 [0x910048c004f1368470500400c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000000400000000010000000000000000000000080000000000000000000 [0x358ac008f113c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000400000000000000000002000000000000000000000000000040020 [0x3c40135812008850140200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000400000000000000000000000000000000080000000000000000000 [0xd6004f113c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000044000004000001200000000000000000000000000000000000000 [0xf1004ce2d8023489c2640300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000400000000002000000100000020000000000000000000000000000 [0xd6230023c4a91c40300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000400000000000000000002000000000000000000000000000040080 [0xd6048023c48501c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000440000000000000000000000000000000000000000000000041000 [0xf134802358120300300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000404000400002100000000100000000000000000800000000000000 [0x3c401358be008ce290022a4800ec0301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000400000000100000000000000000000000800000000000000000800 [0x3c401358b00085302c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000440020000000000000000000000000000000000000000000000000 [0x358d2008f13140200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000100000001000000000000000000000000000000000000000000000100 [0x300013c4e00200300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000004400000000004000000000000004000000000000000000000000000 [0x3c401368d6008aa1b80200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000004400000000000000000000000000400000000000000000000040000 [0x3c401358013686a0480300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000004000000004000000000000000000000000000000000000000000000 [0xf1004da2d80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000100000000004000400000000000000000000000000000000000000100 [0xb6004f1380a60200400800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000100000000000000000000000000000000000000000000000000040000 [0xf1380020480100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000000000000000000002000000000000000000040000 [0xf100461004ea0480200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000000000000000000000020000000000000040000100 [0x3c401164013a81e0200300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2002000000000000100000000000000000000000000020000000000000000 [0x3c4e5008b01040200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000000000000000100002000000000000000000000100 [0xf10047400461004ea0200201000] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk11
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk11 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x4000000000000004000020000000000000000000800000000400000000000 [0xa1004f22d8530b80400800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000020000000000000000000000001000 [0x71004f20300200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x2200000040000000000001000400000000000000000000000000000000000 [0x3c4013489c008ed2380200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2040000000080000000000000002000000000000080000000000000000080 [0xea004f12140231c4f01c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000400000000000000000020000000000000000000000 [0xf1004ea004a61640200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000100000000100000000000000000800000800000000 [0x3c401290012003b008ea08c0201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000000000100000020000020000000000000800000000 [0xf11c40223059008ea08c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2040000000001000000000000000000100000000000000000000000000000 [0xf1004ea300021d00100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2040000000000004000000000000000000000020000000000000000000000 [0xf1004ea2d8021640100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20400004000200000000000000000000000000000000000000000000000a0 [0x3c4013a80135801314070140301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20400000400a0000000000000000000000000000080000000000000000020 [0xf1004ea3480231c4f008c50140201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2040000040000000000000000000000000000000080000000000000001000 [0x3a8013c44f008d20300200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2200000000000004000000000000000000000000000000000000000000120 [0x3c4013b4b6008080140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2040100000000004000000800000000000000000000000000000000000000 [0x3c4012d8013a8e026c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000800000000000000001000 [0x53004f20300200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000000000000400000000020 [0xf20b8020140100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000000000000000000001000 [0xf20300200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000000000000000000000900 [0x3c80102c010200100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000800000000000000000020 [0xf214c020140100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000000000800000000000000000000 [0xf214c0200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000004000008080000000000000000000 [0x3c86e0085713c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000002000080000000000000100000 [0xf20046113c020500100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000000002000080000000000000000000 [0xf20046113c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000000000020000000000000000000000000020 [0xf2004710140200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000500000000100020000000000000000000000000000 [0x3c80129880008a41c40200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000020000000000000000020000000000400000001020 [0x3c82e03003284590140300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000402000000040000000000000000000000000 [0x3c801238851980300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000100000000000020000000000000800000000 [0xf20048c1640208c0100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000000100000000000020000000000000000000000 [0xf20048c1640200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000200000000000000000800000000000000000000 [0x99004f214c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000000200000000000000000080000000000000100000 [0x3c8012640113c010500101000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000100200000000000000000000000000000000000000 [0xf2290022640100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000100000000000000000000000000000000000000000 [0xf22900200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000020000000000020000020000000000400000001000 [0x71004a1164023c82e0300300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000000400000000000020000000800000000000000000000 [0xf2004a60047114c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x4000000000000004000000000000000000000000000000020000000000000 [0xf22d8020d40100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000000010000200000000000000000000000000000000000000 [0xf22b0022640100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000000010000000002000000000000000000020000000001000 [0x3c801214012b0350300300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000040000000000000000000000000000000000000000a0 [0xf2004aa004070140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000004000000000000000000000000000000000400000000020 [0x3c8b60b8030140100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000000010020000000000000000008000000000000000000000 [0x3c8a1008ac15c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000004000000000000000000040000800000000000000000000 [0x198013c8b614c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000004000000000000000000000020800000000000040000000 [0x1640114c013c8b60780300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000004000000000000000000000000800000020000000000000 [0x3c8b6008530d40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000000004000000000000000020000000800000000000000001000 [0xb61c45300cf20300200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x4000000404000400000400000000000000000000000000000000800000000 [0xd6004f2338be00ca608c0200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x4000000004000000000000000000000000000000800000000000000000000 [0x3c8ce14c0300400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x4000000000020000000001000000000000000000000000000000000000000 [0xf2004c52700200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000001000000000000002000000000000000000000000000000000 [0xf2300022140100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000001000000000000000000000000000000000000000000000000 [0xf23000200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000000400000020000000000004002000000000000000000000000 [0x2f8013c8a11b8031840100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000001004000000000000000000000000800000020000000000000 [0xf2300b600c530d40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000001000000001000000000000000000000000000000800000000 [0x3c8c02700308c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000021000000000000000000000000008000000000000000000000 [0x3c8c0008c515c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000000020000000021000000000000000008000000000400800000020 [0x3c8013149c008570b802284230140301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000000020000000001000000000000000008000000000000000000100 [0x3c8013149c15c030200100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000004000000000000000000000000000000000000000000000000000 [0xf23380200400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x4000000040020000000001000000000000000000000000000000800000020 [0xf2004d227002314230140300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000004000004000000000000000000000000000000000000000000020 [0x3c8ce2d8030140100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000004000000000000000000000000000020000000000000040001000 [0x16401078013c8ce0300300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000004000000000000000000000000000020000000000000000000000 [0x3c8ce1640300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000040020000000000000000000000000000000000000000000000080 [0xf2004d2004c501c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000040000000004020000000000000000000000000000400000000000 [0x348012a8a1008f20b80200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4000000400000400002000000000000000002000000000000000000100000 [0xf22f8022a461008d60500200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000000400000000002020000000000000000000080000000000000000000 [0x3c8d6008a92840213c0100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000000400000000000000000000000000000000000000000000000000000 [0xf23580200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000000404000000000400000000000000000000800000000000000000000 [0xf235802338a614c0300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x4002004000000000000000000000000000000008000000000000000000080 [0xf2368023945701c0300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x4000004004000000000020000000000020000000000000000400040000000 [0xda004ce004a11c4023c82e0780301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000004000000000000020000000000000000008000000000000000000000 [0x3c8a1008da15c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4000004000000000000001000000000000000000000000000000000000000 [0x3c8da2700300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000004000000000000000000000000000000000000000000000000000000 [0xf23680200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4000004004000000000000000000000000000020000000000000000000000 [0x368013c8ce1640300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000004000000000004020000000000000000008000000000400000000000 [0xf2368022a8a1008570b80200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4002000000001000004000000000000000000000000000000400000000000 [0x3c8012a801394c00b80300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4002000000000000004000000000000000000000000000000000000000080 [0xf2004aa004e501c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4000100000000000000000000000000000000000000000000000000000800 [0x3c8013800102c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4002000000021000000000000000000000000008000000000000000000020 [0xf2004c515c02394c00140300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x4040000000020000000000000000000000000000000000800000000000900 [0x3c8013a8013140b0083b0200201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4008000000000000000000000000000000000020000000000000000000020 [0xf2004e7004590140200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4008000000000000000000000000000000000000000000000400040000020 [0x39c013c82e0081e0140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4008000000000000000000000000000000000000000000000000040000000 [0xe7004f20780200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4040000000000000000001000000000000000008000000000000000000800 [0x3c8013a89c0085702c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4040000000000000000000000000000000000000000000000000800000000 [0xf2004ea08c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x4042000000000000000021000000000000000008000000000000000000000 [0xf2004e5284023a89c15c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4040004000000000000020000000000000000000000000000400000000020 [0xea368023c82e008a10140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4040004000000000000000000000000000000000000000000000000000000 [0xf2004ea3680200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x4042000000020000000000000000000000000000000000000000000000000 [0xf2004ea004e53140200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk12
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk12 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x40000000000001000000000000000000000000008000000000000000000000 [0xc0004f615c0200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000001000000000000000000000000000000000000000 [0xf62700200400] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000020020000000000100 [0x10435008f60200200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x6000000400000000002000000100000000000000800000000000800000000 [0x3c8f1008a9230023585308c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4200004000000400000000200000000000002000000000000000000000000 [0x3c8da2f8033b4991840300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x4200004000000000002100000000000000000000000000000000000000000 [0xed2a4023c8da2900300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x4200000000000000002100000000000004000000000000000000000000000 [0xed2a4023c8a41b80300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x6000000000000400000000000000000020000020000000000000000000000 [0xf12f87100cf21640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x6000000000000000002100000000000000000000000000000000000000000 [0x3c4a9008f22900200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000000000004000 [0xf60380200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000000000000080 [0xf601c0200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000000000000000 [0x3d80100400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000020000000000004080 [0x1040e008f601c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000000800000080 [0x23004f601c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000004000000000000000000000000100 [0x6e004f60200200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000008000000000000000000000 [0xf615c0200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000100000000000000000 [0xf61100200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000020800000000000000 [0x41004f60ec0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000002000000000000400000000000 [0x3d8610b80300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000008000000000000000000080 [0x3d85701c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000100000000000000000000000000000080 [0x80004f601c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000004000000000000020000000000180 [0x6e0d4023d80801c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000004000000000000000000000001000 [0xf61b8020300100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000002000000000000008000000000000000004000 [0x3d857008910380200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x40000000000000000004000000000000004000000000000000000000000800 [0x3d8012a86e02c0300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000000000002000000000000004000000000000000000000000000 [0xa9004f61b80200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000100800000000000000000000100000000040100080 [0x29044008f60781400c9b01c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000001000000000000000000000000000000000004000 [0x9c004f60380200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000001000000000000000000000000000000000000080 [0x3d89c01c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000002000000000000000000008000000800000000000000 [0x15c013d8a90ec0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000401000000000000002008000000000000000000080 [0x3d861008a62705701c0400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000002000002000000000000000000000000000000000180 [0x2a401244013d80801c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000002000000002000000000000000000000000000000000 [0xa9004f62140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000002000000000000004000000000000020000000004000 [0xf62a4021b8350380300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000004000000000000000400000000000000000000000000 [0xf6004aa1a80200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000000004000000000002000000000000000020800000000000000 [0x85104023d8b60ec0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000004000000000000000000000008000000020000000000000 [0x3d8b615c030d40100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000004000000000000000000000000000000000000000000000 [0xf62d80200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000100000000000000000000000000000000000000000000 [0xf62c00200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000004000000000002000000000000000000000000000000080 [0x2d8013d88501c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000004000000000000100000000000000000000000000000000 [0xf6004b62000200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000001000000000000000000000000000000000000000000000000 [0xf63000200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000400000000002002000000000000000000820000000000100 [0xbe00491004850d4023d83b0200301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000400000000000000000000000008000000800000000000000 [0x3d857008be0ec0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000001000000000000000000000000000000000000000800000000 [0xf63000208c0100800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x40000000440200000000000000000000000000000800000000000000000800 [0xf6004d6348023245302c0300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x40000000004000000000000000000000000000000000000000000000004000 [0xce004f60380200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000200000000000000000000000000000000000000000000000000 [0x3d8013240100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000020000000000000000000000002000000000000400000000000 [0x314013d8610b80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000020000000000000000000000000000000000000000800000080 [0xf600423004c501c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000001000000000000000000000000008000000000000000000080 [0x300013d85701c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000020000000001000000000000000008000000000400000000080 [0x3d82e008c52705701c0400800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000020000000001000000000000000000000000000400000000080 [0xf60b8023149c01c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000200000000000000000000004000008800000000000000041000 [0x3d86e008c914c0215c120300300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000200000000000000000000004000000800000000000000000000 [0x3d86e008c914c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000200000000000000000000000000000800000000000000040000 [0xf600453004c90480200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000200000100000000000000000000000000000000000000001000 [0xf6004c92c0020300100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000200000000000200000000000000000000000000000000000100 [0xf600499004c90200200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40000000040001000000020000000000000000008000000000000000000000 [0xc0284023d8d215c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000040000000000000000000000000000000000000000000000000000 [0xf63480200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000004000000000000200000000000000000000000000000000000120 [0x3d8ce00899004080140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000004000000000000000000000000002000000000000400000000000 [0x338013d8610b80300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000040000000000000000000000000000008000000000000000000000 [0x3d8d215c0300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000040000000000000000000000000000000000000000000000000100 [0x3d8d20200300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000400200000000000000000000000000000000000000000000000800 [0xf6004d6004c902c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000400000000100000000000000000000000000000000000000040000 [0x3d801358b00480300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000400000000000000000000000000000000000000000000000100000 [0xf6004d60500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000400200000000000000000000000000008000000000000000000000 [0xf6004d6004c915c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x40000004040000000004001000000000000000000000000000000000000020 [0xf636802348aa0089c0140200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40000004000000000000000000000000000400008800000000000000000000 [0x1a8013d8da15c0314c0100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000002004020000000400000000000000000000000000000000000000000 [0x3d80136401338c52980300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000002000000000100000000000000000000000000000000400000000000 [0x3d801364b00b80300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000002000000000000400000000000000000000000000000000000000080 [0x3d801364a601c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000004000000000000000000000000000000000000000000000000000000 [0xf63680200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000002004020000000400000000000000000000000000000000000000080 [0xf6004d9004ce314a601c0400c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000004000001000000020000000000000000000000000000400000000000 [0xda284023d8c00b80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000004000000000000021000000000000000000000000000000000000080 [0xda284023d89c01c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000004000000000000000000000000004000000000000000000000040000 [0x368013d86e0480300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000004040000000004000000000000000000008000000000000000000000 [0xf636802348aa15c0300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40040000000020000000000000000000000000000000000000400000000000 [0xea004c5004f60b80200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40002004000000000000000000000000000000000000000000000000000000 [0xe5004f63680200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x400020000400000000000010000000000000000000000000000000000000a0 [0xf6004e534802270070140300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40002000000000000000020000000000000000000000000000000800000000 [0xf6004e5004a108c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40040000000000000004000000000000000000000000000000400000000080 [0x2a8013d82e008ea01c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40040000000000000000000000000000000000000000000000400000000000 [0xea004f60b80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40042000000000000004000000000000000000000000000000000000000000 [0xf6004e5004ea2a80200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40040000040000000000000000000000000000000000000000000000000000 [0xf6004ea3480200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40040000000021000004020000000000000000000000000000000000000020 [0xf6004c5004ea2a802300a10140301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000000000000000000000000000000 [0xf63b40200400] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk13
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk13 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x200000000000000000002000000000000004000000000000020000000000000 [0x3e4a90086e0d40200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x44000004000021000000000000000000000000000000000000000000000000 [0x36801314013d8f23000300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000000000000000004000000000000000000000001000 [0x3d8f11b8030300100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40200000004000000000000000400000000000000000000000000000000000 [0x3d8013b4ce2380300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000402000000000000400000000080 [0x3d8ed1842e0106a01c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000400008000000000000000000000 [0x1a8013d8ed15c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000000008000000000000000000000 [0x3d8ed15c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40200000004000000000000000000000000000000000000000000000000000 [0x3d8ed3380300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40200000000000004000000200400000000000000000000000000000000000 [0x3d801264013b4b62380300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40200002004000000000000000000000000000000000000000000000000000 [0x364013d8ed3380300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40200000044200000000000000000000000000000000000000000000000000 [0xf63b402348ce3240300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40200000004000000000001000000000000000000000000000000000000000 [0x3b4013d8ce2700300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000000000000000000000000800800000000040100000 [0xf600453004f111c1e0500400c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000000000000000000000000800000000000000040000 [0xf100453004f60480200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x42000000000000400000000000000000000000000000000020000000000080 [0x3d8012f8013c43501c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000000002000000100000000000000000000000000000 [0x3d8f1008911d00200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000000000002000000000000000000820000000000100 [0x21435008f63c43b0200400800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000000000000000004000008000000000000000000000 [0x3c46e008f615c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x42000000000000004000000000000000000000000000000000000000004100 [0xb6004f63c40e0200400800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000001000400000000000000000000000000000000000 [0xf1004f6270022380100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x42200000004000000000000000000000000000000000000000000000000100 [0x3c4013b4013d8ce0200300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x42000000040200000000000000000000000000000000000000000000000000 [0x3d8f1008d23240200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x42000000000000400000000002000000004000000000000000000000000000 [0x2f801244013d8f11b80300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x44000000000000000000001000000000000000000000000000000800000000 [0x3d8f22700308c0100800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000004000008000000000000000000080 [0x1b8013e45701c0300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000000000100000000000040000 [0xf9004440480200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000000000000000000000004180 [0x3e40e0080801c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x44002004000001000000000000000000000000008000000000000800000000 [0x3d8f23000339457008da08c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x44002000000000000004000000000000000000008000000000000000000020 [0xf63c8022a857008e50140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000000000000820000000004000 [0x3e43b008350380200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000000000000000000000100800 [0xf90041402c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000008000000800000000000100 [0x3e4570083b0200200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000008000000000000000000000 [0xf915c0200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000000000000080000000000000000100 [0xf913c020200100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000000000000004000000000020820000000004100 [0x3e46e0ec03104350080e0200200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000120000000000004000000000000000000000100000 [0xf9004a42846e0500400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000020000000000100000000000000000000000000880 [0x1d0012840b008f901c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000002000100100000000000800000000000000000 [0x3e401244740088011c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000000002000000004000000000000000000000000000 [0x91004f91b80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000100000000000100000000000000020000000000000 [0xf9004a4004740d40200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000000020200000000000000000080000000000000000000 [0x28499008f913c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000000002000000000000000000000000020000000000000000 [0x3e4a91040300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000002000000000000000000000000000800000000000100 [0x3e4a90083b0200200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000002000000000000000000000000000000000000000100 [0xf92a4020200100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000002000000000000000000020000000000000000000000 [0xf9004a91640200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x200000000000000404000000000000000000000000000000020000000000000 [0x3e4012f8012d8010d40101000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000000002000000000000000000800000000000000 [0x3e485008be0ec0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x200000000000000004002000002000000000000000000000000000000000080 [0x2d801244013e4a901c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000000010100000000000000000000080000000000000000000 [0xf9004ac004a413c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000000002100200000000004002000000000000000000000000 [0xf92a4022906e008991840200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000002000200000000000002000000000000000000100000 [0x3e4a900899184020500100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000004000000000000000000000000000000000000000000080 [0xb6004f901c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000000100000000000000020000000000000000000000000000 [0xf9004b01c40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000000000000000002000080000000000000100000 [0xf9004be0046113c020500101000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000000000000000000008000000000000000000000 [0xbe004f915c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000000000000000000000000000000400000000000 [0xf9004be0b80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000000002000000000000000000000000000000000 [0xf9004be2140200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000100000000000000000000000000000000000000000 [0x3e4012f8012900100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000002000000100000000000000000400000000000 [0xf9244022f8740b80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000002000000000000000000000820000000000080 [0xf9244022f83b0083501c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000000002000000000000080000000000000000000 [0x3e485008be13c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000200000000000000000000000000000000000000 [0x3e4012f8012640100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000000002002000000000008000000000000000000000 [0x2f801244013e48515c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000000400010000000000000000000000000000000000000000000 [0x3e4012f8012b00100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000400002000000000000004000008000000000000000000000 [0xbe004a90046e004f915c0201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000000400000100200000000000000008000000000000000000000 [0xf9004be004a40049915c0201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000000400010000000000000000000008000000000000000000000 [0xf9004be004ac15c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x200000000400000400000000000000000000000000000100000000000000800 [0x3e401358012f84402c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x200000000000200000000100002000000020000000000100000400000000000 [0xf9004c92900224471008440b80201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200000000000020000000001000000000000000000000000800000000000000 [0x314013e49c0ec0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000001400000000200000000000000000000000000000000000000 [0x3e401300012f8012640101000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000001000000000000000000000000000000000000000000000000 [0x3e4013000100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000000200000000000000000000020000000800000000000000000080 [0xf9324021c45301c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000080000000000000000000000000000080000000000000000000 [0xf9004c713c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000000400000000000000000000000000000000800000000000000000080 [0x358013e45301c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000000040000000100000200000000000000000000000000000000000020 [0x3e401348b0008990140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000000200000100000000000000120000000000100000000000000800 [0x3e4c9008b01d07100c4402c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000000400000000000020002000000000000000000000000000000000080 [0x2840135891008f901c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x200000002400000400000000000000000020000000000000800000000000000 [0x3e4013580136471008be0ec0201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200000002000000000100000000000000000000000800000000000000000000 [0x2c0013e4d914c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000002000000000000000000000000000000000080000000000000040000 [0x3e4d90084f0480200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000000400200000000120000000000100000000000000800400000000000 [0x358013e4c9008a4284021d03b0b80301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000002000000400100000000000000000000000000000000000000000000 [0xf9004be004d92c00200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000002000000400000000000000000000000000000000000000000000000 [0xf9364022f80100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200000004400000400000120000000000000000000000000000000000000000 [0xf9004d62f802368a42840300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000004000000000002000000000000000000000080000000000000000000 [0xda004a9004f913c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000002400200000000000000000000100000000800000000000000000800 [0xf936402358011d0013245302c0301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200000100000000000000100000000000000000000000000020000000000000 [0x3e4e0008a40d40200800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk14
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk14 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000002000000000000000000000000 [0x3ec011840100800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x202000000000000404000000000002000000000000000000000000000000100 [0x3e4012d8012f885008f10200201000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x200200000000001000000000000000000000000000000000000000000000000 [0xf93b4023000100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x200002000000080000000000000000000000000000000000000000000040000 [0xf9004c7004e50480200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200000100400200000000000002000000000000000000000000400000000800 [0x3e401380d60b8033249102c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200000100000001000000000000000000000000008000000000000000000000 [0xe0004c0004f915c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000100000000400100000000000000000000000000000000000000000000 [0xf9004e02f8022c00100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200002000000000000000000000000000000000000080000000000000000100 [0x3e44f008e50200200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200000102000000400000000000000000000000000800000020000000000000 [0xf9004e02f802364530d40300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x200040000040000000000000200000000000000000080000000000000040020 [0x3e4d20084f048023a8990140300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200040000000000000000000200000000000000000080000000000000000000 [0x3a899008f913c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200040000000000000000000000000000000000000000000000000000000800 [0xf93a80202c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x200200000000000000010100000000000004000000080000000000000000000 [0xf93b4022b0012906e13c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200200000000000000000000000000000000000000000000000000000000000 [0xf93b40200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x202000000000000000000000000000000000000008000000020000000000000 [0x3e457008f10d40200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x200200002040001000100000000000000000000000000000000000000000000 [0xed004f934802364c02c00300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x200200002040000000000000000000000000000000000000000000000000000 [0x3b4d9008f93480200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200200000400000000012000000000000000000000000000000000000100000 [0x3e4ed2a403358ac0500300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x202000000000000000000000000000000000000000000020000000000000000 [0x3e4f11040300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x200240000000000000000000000000000000000000000000000000000040000 [0x3e4ed008ea0480200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x202000000000000004002000000000000000000000000000000000000004000 [0xf93c4a900cb60380200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x202000000000000004000000000000000000000000000000800000000000080 [0xb60ec023e4f101c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x202000000000000000000000000000000004000000000000800000000000080 [0x6e0ec023e4f101c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x202000000000000400000000000000000000000000000020020000000000100 [0x3e4012f80110435008f10200201000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x240000000000000000000000002000000000000000000000000000000000000 [0xf6004f92440200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x204000004000000000000000000000000000000008000000000000000100000 [0x3c8013e457008da0500200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x204000000000000000000000000000000004002008000000000000000000000 [0x3c86e00861004f915c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x204000000000000000000000000000000000000000000000800000000000100 [0xf9004f20043b0200200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x202002000000000000000000000000000100000000000000000000040100000 [0x3e4f1394031d01e0500300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x204000000400000400000000000000000000000000000000000000000000000 [0x3e4013c8d62f80300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x204000000000000400000000000000000000002000000000000000000000000 [0xf9004f22f8021840100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x240000000000000000000000000000000004000000000020020000000000000 [0x3e4013d86e008410d40200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x240000000000000000000000000000000000000000000820000000000000000 [0xf600447004f91040200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x204000004000000000010100200000000004000008000000000000000000000 [0x3e4012b0013c8a41b8033689915c0301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x240000000000000000000000000000000100000000800020000000000100000 [0xf6004f9104021d0530500300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x242000000000000004000000002000000000000000000020000000000000000 [0xf1004f62d8023e4911040300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x240000000000000004000000000000000004000008000000000000000000080 [0xb6004f91b8023d85701c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x240000000000000004000000000000000000000000800000000000000000000 [0xf9004f6004b614c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x240000000000000000002000000000000000000000000020000000000000000 [0x3d8013e4a91040300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x240000000000000404000000002000000000000000000000000000000000080 [0xf62d8023e491008be01c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x240000000000000400000000000000000000000008000000000000000000000 [0xf9004be004f615c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000000000000100800 [0xfb0041402c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000000000000040000 [0xfb0480200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 6 0x242000000000000404002000002002000004000008000020820000000004180 [0x3e491008851b83500cf10200700c04000b63e4a9008f62d85700c6e0d4022440e02003010002f803, 0x48515c023e46e0ec0310435038033d8f102007010051b80121457008910380800c03000a92a401, 0x91] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000000000040100000 [0xfb0041e0500200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x800000000000001000000000000000000000400020000000000000000004000 [0x3ec013006a008590380200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x800000000000000000006000000000000000000000000000000000000001000 [0x3ec012a8a90300300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000800400000000100000000000000000000100080 [0xfb0048e0500226c6801c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000400020000000000000000104000 [0x3ec011a801164140380300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000100000000000000000000000000 [0xfb1a00200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000002020000000000000040040000 [0x184590081e004fb0480200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000800000000000000000000000000000000000000 [0x3ec0126c0100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000002000000000000000000000000000040020 [0x48013ec850140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000400000000000100000000000000000000000040000 [0x29874008fb0480200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000100800000000000000000000000000000040100080 [0x3ec0129001078140089b01c0201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000001000400000100000000000000000000000000000 [0xfb0048e0049c1d00200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000002000000000000100000000000000000000000000000 [0x3ec012a4011d00100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000400800000000000000020000000000000000000000 [0xfb004a60049b1640200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000004100400000000000000000000000000000000000040000 [0xb6298023ecb00480300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000100000200002000000000000080000000000000040000 [0x26485008fb2c04f0480400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000010400000000000000400000000000000000000100000 [0x3ec012b0012986a0500300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000010400000000000000400000000000000000000004080 [0xfb004ac038022986a01c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000004100000000000000100000000000000000000040000000 [0xfb2d8022c0740780300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000100400000000000000002000000000000000040000000 [0x3ec01184012c0a60780300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000001000000000000000000000000000000000000000000040000 [0xc0004fb0480200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000400000001000000000000002000000000000000000000000 [0x3ecbe270031840100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000400000000200000000000000000000000000000000000000 [0xbe004fb2640200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000001000000000000000000000000020000000000000000000000 [0xc0004fb1640200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x800000000000281000000000000400000000400000000000000000000000000 [0xfb004c931c023008e1a80300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000001000000400000000000000000000000000000000000000000 [0x3ec01300012980100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000001000000000000000100000000000000000000000000000000 [0xfb004c02000200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000001000000000000000000100000000000000000000000040000 [0xc000474004fb0480200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000001000000000000000000100000000000000000000000000000 [0x3ec01300011d00100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000001000000000800000000000100000000000000000000004000 [0x3ec013000126c680380300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000001000000000800000000000002000000000000000000040000 [0x3ec01300610089b0480200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000020000000000000000000000000000000000000000000000100 [0xc5004fb0200200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000001000000400800000000000000020000000000000000000000 [0xfb004c0004a60049b1640201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000001000000400000000000000000000000000000000000040000 [0xc0004a6004fb0480200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000080000000400800000000000000000000000000000000000000 [0xfb004a6004c726c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000002040000000100000000000000000000000000000000000000000000 [0x364013ecd22c00300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000000000002000000000000000000000000000000020 [0x348013ec850140300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000004000000002000000000000000002000000000000000000000000 [0xfb004ce004a91840200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000004000000000001000000000000002000080000000000000001000 [0xfb0046113c023389c0300300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000002000000000000000000000000000000000080000000000000040000 [0x364013ec4f0480300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000400000000000000000000000000000000000100000000000100000 [0x3ec44008d60500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000100000000004000000000000000000000020000000000000000000000 [0x380b6008fb1640200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000100000000000002000000000000000000000000000000000000000000 [0xfb004e02a40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000004000001000000000000000000000000000000000000000000000000 [0x3ec01368013000100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000100000001000000000000000000000000000000000000000000000000 [0x3ec01380013000100c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk15
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk15 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000000020000000000100000 [0x41004fd0500200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x802000000000000000000400000000000000000000000000000000040000000 [0x3ec013c4a60780300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x800040000000000000000000200000000000000000080000000000000040000 [0xea264023ec4f0480300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800008000000081000010000000000000000000000000000000000000000000 [0xfb004c7004e7300022b00101000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800008000000000000000400000400000000100020000000000000000000000 [0xfb39c0223868008a61640200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800008000000000000000000000000000000000000000000000000000000080 [0x3ece701c0300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000100004000000000000000400000100000000000000000000000001000 [0x3ec01380011d0013388e0300301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800008000000000400004000000000000000000000000000000000000000000 [0x3ecbe008e72a80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800008000000000400000000000400000100000000000000000000000000000 [0x3ece70088e004be1d00200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800040000000000000000000000000000000000000000000000000000000100 [0x3ecea0200300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800008100004000000000000000000000000000000080000000000000001000 [0xe0004fb13c0239cce0300300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800008000000200000000000000000000000000000000000000000000100000 [0xfb004c9004e70500200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800040000000000000000000000000000000000000000000800000000000100 [0x3a8013ec3b0200300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800040000000000000000000000000000000000000000000000000040000100 [0xfb3a81e0200400400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800040100000001000000000000000000000000000000000000000000000100 [0x3ec01300013a8e00200300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800040002040000400000000000000000000000000000000000000000000000 [0x364013a8d2008fb2f80200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800040000000001000100000000000000000000000000000000000000040000 [0xc0004fb3a8b00480400800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800040000000000004000400000000000100000020000000000000000000000 [0xfb3a8b600c74004a61640200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800040100000000000000000800000000100000000000000000000040000000 [0xfb004ea3809b00c740780200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800040004000000000000000000000000000000000000000800000000000800 [0x3ec013a8da0083b02c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800200000040001000000000200000000000000000000000000000000000000 [0x3b401300013ecd22640300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800200000000000400100000200000000000000000000000000000000000000 [0x2f8012c0013eced2640300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800200000000000000000000000002000000000000000000000000000000000 [0x3eced2140300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800240002000000000000000000002000000000000000000000000000040000 [0x3b4d9214033ecea0480300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0xa00000100000000000000000000000000000000000000000800000000100000 [0x3ec013e4e00083b0500200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0xa00000000000000000000000000000000000000000000000000000000000020 [0x3ecf90140300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x804000000000020000000001000000000000000000000000000000000100000 [0xfb3c8023149c0500300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x802000100000000000000000800000000100000000000000000000040000000 [0x3ec013c4013809b008740780201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x802000000000001004100000000000000000000020000000000000000000000 [0xf1004c02d8023ecb01640300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x840000000000001000000100000000000000000000000000000000000000000 [0x3ec013d8c02900300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x840000000000001000000000800000000000000000000000000000000000000 [0xfb004f63000226c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0xa00000000000021000000000000000000000000000000000000000000000000 [0xfb3e402314013000100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0xa00000000000001400000000000002000000000000000000000000000040000 [0x3e401300012f885008fb0480201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0xa00000000000000400000000200000000000000000000000000000000040020 [0x3e4012f801048013ec990140301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0xa00000002000000000000000200000000000000000000000000000000000000 [0x3e4d9008fb2640200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000000000000000000000100 [0x3f4010200100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0xa00200000040000000000000000000000000000000080000000000000000000 [0xed004fb3e4d213c0400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0xa00200000000001000000000000000000000000000080000000000000000000 [0xfb3e4ed00cc013c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0xa00000100000001000000000000000000000000000000000000000000000000 [0xfb004f9380023000100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0xa04000000000020000000000000000000000000000000000000000000000100 [0xf9004f2004c5004fb0200201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0xa04000000000001000000001000000000000000000000000000000000000800 [0xfb3e4023c8c02700302c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000000000000000000104080 [0x500e008fd01c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000000000000000000100000 [0xfd0500200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000000000000000000041800 [0x3f4120080c02c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000000000020000000001000 [0xfd004350300200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000002000000000000020000000000000000000000000000 [0x3f4a91c40300400] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000200400000020000000000000000000000000000 [0x990048e004fd1c40200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000100000000000000100000000000100000 [0x20044008fd0500200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000500000000000000000000100000 [0x1a0013f46a0500300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000040000000000000000000001000 [0xfd004660300200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000000000000800000000000000001000 [0xfd14c020300100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000020000008000000000000000004000 [0x1c457008fd0380200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000000000004400000000000000000000001000 [0x3f46e0086a0300200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000200000000000000000000000020000000000000 [0xfd004990d40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000002000000040000000000020000000000000 [0xfd00466004850d40200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000002000000000000800000000000000000000 [0x85004fd14c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000200000000000040000000000000000000001000 [0x3f401264660300300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000001000000000000000000000000000000040004000 [0xfd0049c0041e0380200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000800000000000000000000100000000000100000 [0x9b00444004fd0500200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000800000000000000000000000000000000100000 [0x9b004fd0500200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000800000000000000000000000000000000000000 [0xfd26c0200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000800000000000100020000000000000000000000 [0x1a0013f49b1640300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000800000000000100000000000000000000100000 [0x26c68008fd0500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000002000000000000000000000000000000000800000000 [0x3f4a908c0300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000100000000000000000000000000000000040000000 [0x3f401290010780100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000021000000000000000000000000000000000004000 [0xfd0049c004a10380200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000002000000000000000000020800000000000000000000 [0x2a459008fd14c0200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000000000000000000000000000000000000000000000800 [0xc0004fd02c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000004000001000000000020000000000000000000000000000 [0xfd004b60049c1c40200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000104000000000000000000000800000000000000000800 [0x3f4012c0012a85302c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000010000200000000000040000000000000000000001000 [0x3f4012b001264660300300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000004000000000000004000000800000000000000000800 [0xfd1b8022a85302c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000004000000000002000020000000000000000000000000000 [0x2d8013f4851c40300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000004000000000002000000000000000000000000000000000 [0xb6004fd2140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000000400000000000000000000000020000000000000800000000 [0xbe00459004fd08c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000004010001000000000000000008000000000000000000000 [0x3f4012d8012b09c15c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000000004010000000000000000000000000000000000000000000 [0xfd004b62b00200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000000400000100000100000000000000000000000000000000000 [0x3f4be008a42300200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000000000000400000000100020000000000000000000080 [0x8e004fd164023006801c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000000000000400000000000000800000000000000000000 [0x3008e008fd14c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000000000000000000000000008000000000000040000000 [0xc0004fd15c020780100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000000000000000000000000000000000000400000000000 [0x3f4c00b80300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000000000000400000000100020000000000000000000000 [0xc02386800cfd1640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000000000000400000000040000800000000000000000000 [0xc02386600cfd14c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000002000000000000000000000000000000000040000000 [0x3f4c0008a90780200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000000000800000100000000000000000000000000000000 [0x3f49b008c02000200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000000000200002000000000000000000000000000000000 [0x300013f4992140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000001000010000000400000000000000000000000000000000000 [0x2b0013f4c02380300800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk16
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk16 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x2004000000000000000000000000000000020000000000000000000000000000 [0xf2004fd1c40200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x2000000004000200000100000000000000000000000000000000000000000000 [0xfd004da004c92c00200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x2000000000400000000004000000000000000000000000000000000000000000 [0xfd358022a80100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000281000000000800000000000000000000000000000000104000 [0x30001324c726c033f4140380300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000000080000000000000000000000100000000000000000000004000 [0xfd004c7004680380200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000080000000000000000000000000000000000000000000104000 [0x31c013f4140380300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000021000000000000000000000000000000000000000000000800 [0x300013f4c502c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000000200000000400000400000000000000000000000000000100000 [0x3f401324012988e0500300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000000080000000400800000000000000000000000000000000100000 [0x3f40131c9b008a60500200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000040200000104000000000000000000000000000000000000000800 [0xfd004b0004d2324aa02c0400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000040000000100000000000000000000000000000000000000000000 [0xfd004d22c00200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000004001000000000000000000000000000000000000400000004000 [0xce0b8023f4c00380300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000400000000000000000000100000000000000000000000000000000 [0xfd004d62000200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000400000000000000000000000000000008000000000000000100000 [0x15c013f4d60500300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2000000002000000004012000000000000000000000000000000400040004000 [0x3f4012b001364a90b8032d81e0380301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000000404000000000000000000100000000000000000800000000000000 [0xfd35802338800ec0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000000400200000000000000000000004000000000000000000000000000 [0x3f4d6008c91b80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000000400001000000000800000100000000000000100000000000100000 [0xc00049b00480110023f4d60500301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000002000000000012000000000000000000000000000000000040000000 [0xfd004d9004ac004a90780201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000002000000000000000000000000000000000000000000000000000000 [0x3f4013640100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000000004000000000000001000000000000000000000000000000000100000 [0x3f4013689c0500300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000004000000000000000000000000000000008000000000000000000800 [0x368013f45702c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000002000001000000001000000000000000000000000000000000000000 [0x3f401364c02700300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000000004000000000100000002100000000000000000800000000040000000 [0x3f491008da2c08c00c470780200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x2000040000000000000000000000000000020000000000000000400000000000 [0xea00471004fd0b80200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2000002000000000000000000002000000000000000800000000000040000000 [0x39491008fd14c020780100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2000000100000001000000000000000000000000000000000800000000100100 [0xc0004fd3801400c3b0200200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000000100000000000000001000000000000000008000000000000000100100 [0xfd15c0227014008e00200200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000100000000000000000000000000000000000000000800000000100000 [0x3f4e00083b0500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000002000000000000000000000000000000000000000000000000000000000 [0x3f4013940100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000000100000020000000000000000000000000000000000000000000000900 [0xfd3140b00ce00200200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2000008000000000000010400000000000000400000000000000000000100000 [0x3f40139c012b0012986a0500301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2000002000000000004100000000000000100000000000800000000040000000 [0xfd004e5004b01d0022d8470780301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000002000000000000000000002000100000000000000020000000000100000 [0xfd004912004100ce50500200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2000008000000001000000000000400000000400000000000000000000000000 [0xe7004fd3008e1a80400800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2002000000000000400000000000000000000000000000000000000800000000 [0x2f8013f4f108c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2002000000000000000000000002000000100000000000000000000000100000 [0x3c401244013f4740500300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2002000000000000000000000000000000004400000000000000000000000000 [0x3c4013f46e1a80300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000040004000000000000001000000000000000000000000800000000000900 [0x3a8da270033f40b0083b0200200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2002000000000000004000000002000000000000000000000000000000100000 [0x2d801244013f4f10500300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2002000000000000000004000000000000000400000000000000000000000000 [0x3f4f1008aa1a80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2002000004440000000100000000000000000400008000000000000000000000 [0x3c40135801368b01a8033f4d215c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2002000000400000000000000000000100020000000000000800000800000000 [0x3c471008800ec023f4d608c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2002000000400000000000000000000000000400008000000000000000000000 [0xf1004d60046a004fd15c0201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2004000000000000000000000000000000000000008000000000000000100800 [0x3c80115c013f41402c0300c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x2200000000000000000100000000000100100000000000020000000000100000 [0xf9004b000480104023f4740500301000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x2040000000000000004100000000100100000000000000800000000000000000 [0xfd004f6004b0230022d88011c0301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2004000004000021000000000000000000000000000000000000000000000000 [0x368013f4c5008f23000200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2004000000000001000000000000000000000000000000000000000000000000 [0xfd004f23000200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2004000000000000000000000200000000000000000000000000000000000000 [0xf2004fd2640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2004000000000000000000000000000000020000000800000000000000000000 [0x3c8013f47114c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2004000000004000000002100000100000000000020000000000000000000000 [0x3c8ce008fd2a4022908c1640300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2004000000000001000000000000402000000000000000000000000000000000 [0xf2300023f48e2140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000000000000000000000000008000100000000000100000 [0x3f40115c44008f60500200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000000000000000000000000000000100000000040000080 [0x3f4011101e008f601c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2004000100000001000000000000000000000000000000000000000000000100 [0x3f4013c8c0008e00200200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000004000000000000000000008000000000000000000800 [0x3f4013d8012a85702c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000000000002000000000000000000000000000040000000 [0x3f491008f60780200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2040000004000000004000000000000000000000000000020000000000000000 [0x3f4013d801368b61040300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2040000000400000000000000000000000000000008000000000000000000000 [0x3f4d6008f615c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2040000000000001000000100800000100000000000000100000000000000000 [0x3d8c0008fd26c02290801100300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2040000000000001000000100000000000000000000000000000000000000000 [0x3f4013d8c02900300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2040000004000000000000000000000100100000000000820000000000100000 [0x3d801200013f47410403368470500301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2040000000400000000000000000000100000000000000000000000000100080 [0x80004fd3581400cf601c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2200000000000000000000000000000000000000000000000000000000100100 [0xf9004fd050020200100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2040002000000000000000000002000000000000000000000000000000100000 [0x3d8013f491008e50500200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2040000004400000000000000000000000000000000000000000000000001000 [0x3f4013d8da008d60300200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2200000000000000000000000000000000000000000000000000000000100800 [0x3e4013f41402c0300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x2800000000000080000000000000000000000100000000000000000000000000 [0x3f4fb008c71a00200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x2800000000000000000000000000000000000000000000000000000040000080 [0x78013f4fb01c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2202000000000000000100000000000100000000000800020000000000000000 [0xfd3c4022c001200013e4531040301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2200040000000000000000000000000000000000000000000000000000000000 [0xfd004f93a80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2200000000000001000000001000000000000000000000000000000000000000 [0xfd004f9004c02700200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2800000000000000000000000000000000000000000000000000000040000000 [0xfd004fb0780200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2800000000000000000000000000000000000000000000000000000000000000 [0xfd3ec0200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x2800000000000001000000000000000000000000008000000000000000100000 [0x300013ec57008fd0500200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2800000000000000000000100000000000000000008000000000000000000000 [0x3f4fb008a415c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2800000000000000000000000000000000000000000000000800000000000000 [0xfd004fb0ec0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2800000000000001000000000800000000000000000000000000000000100080 [0x3ec0130001050013f49b01c0301000] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x2804000004000000000000001000000000000000000000000000000000000000 [0xfd3ec023c8da2700300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x2800000104000000000000001000000000000000000000000800000000000000 [0xfb004fd380023689c0ec0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x2800000000000200000000400000000000000000000000000000000000004000 [0x3f4fb008c9004a60380200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2800000000000080000010000000000000000000000000000000000000004080 [0xfd3ec022b00e008c701c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x2800008000000000000000400800000000000000020000000000000000000000 [0xfd3ec022980139c9b1640300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2800008000000000000000400000000000000400000000000000000000004080 [0x3ece7008fd038022986a01c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000000080000000000000000800 [0x3fc4f02c0300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000000000000000000000000000 [0x3fc0100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2a00000000000020000000000000000000000000008000000000000000000000 [0xfb3e4023f4c515c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000020000000000000000000000 [0xff1640200400] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk17
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk17 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x8000000000400000000004000000000000000000000000000000000000000000 [0xff358022a80100800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x8000000000000000004110000000000000000000000000800000000000000800 [0x3fc012c0012d847008ac02c0201000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000400000000000000002000000000000000000000000 [0xff004a61840200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000800000000000000000000020000000000000000 [0x9b004ff1040200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000100000000000820800000000104000 [0x3fc741040311c3b008140380200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000400000000000000000000004000 [0xff0046a0380200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000100000000000000000000004000 [0xff004680380200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000002000000000000000000000000000800000000 [0xff0049108c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000400000000002000000000000000000000000 [0x3fc01238011840100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000020000000000004000000000000000000000004000 [0x3fc012846e0380300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000001000400000000000000000000000000000000000 [0x3fc01270012380100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000800000000000100000000000000000000004000 [0x3fc0126c680380300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000400000000000000000000000000000000000000000 [0x3fc012980100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000100800000000000000000000000000000000000000 [0x3fca426c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000104000000000000004000000000000000000000040800 [0xff004b0048022a86e02c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000006001000000000000002000000000000000000000000 [0xff004aa0049c004a91840201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000004020000000000104000000000020000000000040800 [0xff1d00210412008aa2846e02c0400c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000002000000000000000000000000000000000000001000 [0xff004a90300200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000010400000000000000000000000000000000000000000 [0xff004ac2980200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000010000000000000000000000000000000000000000000 [0x3fc012b00100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000004000400000400000000000000080000000000000000800 [0xff004b6298022384f02c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000004000020000000000000000020000800000000000000000 [0x2d801284013fc5911c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000110020000000000000000000000000000000000000000 [0xff004b02b0022840100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000004100000000000000000000000000000000000000140800 [0xb6004b0048023fc1402c0300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x8000000000040000000000000000000000000400000000000000000000040000 [0xff004d20046a0480200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000000080000000000000000000000000020000000000000000000000 [0x3fcc71640300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000001000000400000400000000000000000000000000000000000 [0x3fcc0008a62380200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000001000000000000400100000000000000000000000000000000 [0xff0048e004c02000200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000001000000000000000000000100000000000000000000000080 [0x3fc013006801c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000001400000000000000000000002000000000000000000000000 [0xff004be004c01840200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000001004000000000000100020000000000000000000000000800 [0x300b6200033fc7102c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000200000000400000400000000000000000000000000000000000 [0xff004c9004a62380200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000200000000000000400000000000000000000000000000004000 [0x3fc0132401238010380101000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000080000000000800000000000000000000000000000000000000 [0x3fcc726c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000004000400002000000000000000000000000000000000000000000 [0xff004ce2f8022a40100c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000400000000000000002000000000000000000000000000000000000 [0x3fcd62440300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000400000000000000000000000000000008800000000000000001000 [0xff3585300c570300200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000400000000000000000000000000000000000000000000000000000 [0xff3580200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000040200000000000000000000004400000000000000000000000000 [0x3fc01348013246e1a80300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000400000000000000000000000020000000000000000000000000000 [0xd6004ff1c40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000400000000000000000000000000100000000020000000000004000 [0x3fc011a001358410380300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000400000000000400000000000000000000000000000000000000000 [0xff358022980100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000400000000000000002000000000100000000020000000000004000 [0xff00468004d6244410380400c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000400000000000000002000000000100000000000000000000000000 [0x3fcd6008911a00200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000400000000002000000100100000000020800000000000000000000 [0xff00480004a9164023588c14c0301000] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x8000040000000000000000100000000000000000000000000000000000000000 [0x3fcea2900300400] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x8000000100000000000000000000000000000000000000000000000000000000 [0xff3800200400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8000000004000000000004000000000000000400000800000000000000000000 [0x3fc013686a008aa14c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000004000000000000000000000000000000000000000000400000000000 [0xda004ff0b80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000004000000000000000000000000000000000000000000000000000000 [0xff3680200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000400000000100000000000000000000000000000000000000040800 [0xd62c01200cff02c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000004000000000000400000400000020000000000000000000000000000 [0x368012988e008ff1c40200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000004000000000000000000000000004000008000000000000000000000 [0xff0046e004da15c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000004000000004000000000000000020000000000000000000000000020 [0x3fc01368b6008710140200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000004000000000100000000000000000400000800000000000000000000 [0xda2c06a00cff14c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000004000000000004000000000000004000008000000000000000040800 [0x3fcda0086e048022a85702c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000004000200000004000000000000000000000000000000000000000000 [0x3fcda008c92a80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000004000001400000000000000100020000000080000000400000000000 [0x368011c4013fcc013c032f8800b80301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8000008000000000400004001000000000000000000000000000000000000000 [0x3fc012a80139cbe2700300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000008000000000000000001000000000100000000000000000000000000000 [0xff004e70049c1d00200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000008000000000000000000000000000000000000000000000000000000000 [0x3fc0139c0100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000100004000000004000000400000100000000000000000000000000000 [0xff004e023802338aa1d00300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000008000000000400002000000000000100002000000000000000000000000 [0x3fc0139c012f874008a91840201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000008000000000000010000000000000000000000000000000000000000000 [0x3fc0139c012b00100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000008000000200000000000800000000000000000000000000000000000000 [0x3fc0139cc926c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000008000000081000000000000000000000500000000000000000000104000 [0x3fc0139cc7008c01a0021a8140380301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000008000000080000010000000000000000400000000000000000000000000 [0xff004e7004ac004c71a80201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000008000000200000010000000000000000000020000000000000000000080 [0x3fc01324012b059008e701c0201000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x8002000000004000400000000000000100000000000800000000000000000000 [0xff3c40220001338be14c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8000200000000000000104020000000000000000000000020000000000044000 [0x3fc013b4b0008aa28402104120380301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000200000000000000000000000000000004000000000000000000000040000 [0x3fced0086e0480200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000040000000000000000100002000000000000000000000000000000000000 [0x3a8a4008ff2440200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000040000000000000000100000000000000100000000000000000000000000 [0x3fc013a8a41a00300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000200000000000000100000000000000000000000000020000000000000000 [0x3fc013b4b01040300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000200000000000000004000000000000100000000000800800000000040000 [0x1d0013fced11c032a83b0480300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8002000000000000000002400000000000000000000000000000000000000000 [0xff004a9004f12980200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8002000000000000000000000000000000004000008800000000000000000000 [0x3c46e00857004ff14c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000200000000000004000020000000000000000000000000000000000000000 [0xff004b6004ed2840200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8002000000000000000104000000000000004000000000000000000000000000 [0x3fcf1008b0004aa1b80200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8042000000000000000004000000000000000000000000000000000000040000 [0xff3d8f100caa0480200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8002040000004000000000100000000100000000000000000800000000000000 [0x3c4013fcea29003338800ec0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8002040000004000000000100000000000000000020000000000000000000000 [0xf1004ff3a802338a41640300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8002000000400000000000000000000000000400000000000000000000000000 [0xf1004ff358021a80100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8040000000040200000000000000000000004000000800000000000000040000 [0x3d8d2008ff14c023246e0480300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8004000000000000400000000000000100000000020800000000000000000000 [0x80004ff164023c8be14c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8800000000000000000000000000400000000000000080000000000000000000 [0xff004fb0048e13c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8800000000000000000000000000000000000100000000000000000000000000 [0xff004fb1a00200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8800000000000000000000000000000000000000000000000000000000000000 [0x3fc013ec0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8800000000000000000000400000400000000000000000000000000000100000 [0x3fc013ec012988e0500300c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk18
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk18 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x40000000000000080000000000000000000000000000000000000000000040000 [0xc7005020480200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000100000000000000000000000000000000 [0x1022000200400] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0xa000040000000000000000100000100000020000000000000000000000000000 [0xfd004ea230023fca41c40300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0xa000000000000081000010000800000000000000000000000000000000000000 [0xfd300022b0013fcc726c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0xa000000000000000000000400000000000000000020000000000000000000000 [0x3fcfd008a61640200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0xa000000000000000000000100000100100020000000000000000000000000000 [0x3f40123001200013fca41c40301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8800000100000000000004001000000000000000000000000000000000000000 [0x3fc01380aa008fb2700200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0xa000000000000001000000000800400000000000000000000000000000000000 [0xff300023f49b2380300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0xa000000000000000000002400000000000000000000000000000000800000000 [0x3fc013f4a9008a608c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0xa000000000000200000010400000000000000000000000000000000000000080 [0xff3f402324ac008a601c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0xa000000000000200000000000000000000004000000000000000000000040000 [0xff3f4023246e0480300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0xa000000000000200000000000000000000000400000000000000000000000000 [0x3fcfd008c91a80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0xa000008000000200000000000000000000000000000000000000000000000000 [0x3fcfd008e73240200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0xa000000000040000000000000000000000000000000000000000000000000800 [0x3fc013f4d202c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0xa040000004040000000004000000000000000000000000000000000000000000 [0xfd004ff3d8da00cd22a80200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0xa004000000004000000000000000000000000000000000000800000000000000 [0xff3f4023c8ce0ec0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0xa002000000400000000000000000000000000000000800000000000000000000 [0xf1004ff3f4d614c0400800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0xa002000000040000000100000000000000000000000800000000000000000000 [0xf1004d22c0023fcfd14c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0xa040000000000200000000000000000000000000000000000000000000001000 [0xfd004f6004c9004ff0300201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0xa040000000000000000100000000000000000000000000000000000000000800 [0x3f4012c0013fcf602c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000000000000001020 [0xc005020140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000000000000000000000000000000100 [0x1020200200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0xa800000000000080000000000000000000000000020000000000000000000000 [0xfd3ec023fcc71640300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000000100000000000000000000040000000 [0x102004740780200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000002000000000100000000000000000000000000000000 [0x102004a92000200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000001000000000000000000000000000000000000100 [0x9c005020200200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000002000000002000000000000000000000000 [0x85005021840200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000002000000000000000000000000000000000 [0x1022140200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000000100000000020000000000000000000000 [0x102200021640100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000002000000000000000000000020000000000000 [0x102244020d40100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000000000100100000000000800000000000000000000 [0x408800088c14c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000020000000000020000000000000000400000000000 [0x28471009020b80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000001000000000020000008000000000000040004000 [0x1020049c1c45700c1e0380200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000001000000000000000008000000800000000000800 [0x9c15c024083b02c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000000500000000000000000000800000800000000000000 [0xa414c02408a60ec0300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000000001000000001000000000000000000000000000000000000000 [0x102004c02700200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000010001000000000000000000000000000000000000000 [0x102004ac2700200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000010000000000000000000000000000000000000000080 [0xac0050201c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000010000000000000000000000000000000000000000000 [0x1022b00200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000100000002000000000000000000000000000000000080 [0x2c0910090201c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000000000012001000000000000000000000000000000000000000 [0x408012b0a92700300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000001004000000000000000000000008000000000000000000000 [0x102004c0004b615c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000001000002020000000000000000008000000000000000000000 [0x102004c0004a92840215c0101000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000001000002000000000000000000000000000000000040004000 [0x102004c0004a90041e0380201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000020000000000000000000000000000000000000000000000000 [0x408013140100800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x40000000000400000400000000000000000000000000000000020000000000000 [0x102004be004d60d40200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x40000000000004000000000000000000000020000008000000000400000000000 [0x408011c401338570b80300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000000200000000000000000000000000000800000000000000000000 [0x102004c914c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x400000000000000800000100000000000000000000000000000000000000400a0 [0xc7004ac04802408070140300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000080000002000000000000000000000000000000000000000000 [0x102004c72a40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000080000000000000000000000000000080000000000000040000 [0x31c014084f0480300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000200000000000000000000000000000000000000000000000000 [0x1023240200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x400000000000000a0000010000000000000000000000000000000000000000080 [0x1022b00231cc501c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000000200000000001000400000000000000000000000000000000000 [0x10232402270012380100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000000200000000000000000000120000000000100800000000000800 [0x408c9008741c4021103b02c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000200000000000000000000100000000800000020000000000080 [0x102324021d00114c3501c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000004000000000000000000000000000000000000000000000000000 [0x1023380200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000000200000100000000000000000000000800000820000000000000 [0x408b00ec03324530d40300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40000000000040000000000001200000000000000000000000000000000000020 [0x4080134801270990140300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000004000004000000200000000000000000000000000000000000020 [0x40801338b6008990140200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000004000000000020000000000020000008000000000400040000000 [0xce004a10047115c024082e0780301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000004000000000020000000000020000000000000000000000000000 [0x408ce008a11c40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000040000000000000000000000000000000000000000000000000000 [0x408013480100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000004000400000400000100000000000000000000000000800000000 [0x102338022f88c008a608c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000044000000000000000000000000000000000000000000000000100 [0x40801348ce0200300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000040020000000000000000000000002000000000000000000000000 [0x102004d2004c51840200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000040020000000000000000000000000000000000000000000000020 [0x102004d2004c50140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000400000000000000000000000000000000000000000000000000080 [0xd60050201c0200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x40000000002400200000000100000000000100000000800000000000000000000 [0xd9004d600502324a400c7414c0201000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40000000002000000000010000000000000000000008000000000000000000000 [0x102004d9004ac15c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000000400020000000000000000000000000000000000000000000000000 [0x40801358013140100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000000400000400000100000000000020000000800000800000000000000 [0x102004d6004a41c45300cbe0ec0201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000000400000400000000002000000100000000000000800000000000000 [0x102004d6244022f8740ec0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000002000000000000020000000000020000000000000000400000000000 [0x4080128471008d90b80200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000002000000000000001000000000000000000000000000000000000000 [0x102004d92700200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000002000200000100000000000000000000000000000000400000000000 [0x10232402364b00b80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000002000001000000001000000000000000000000000000000000000000 [0x40801364c02700300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000002000000004010000000000000020000000000000000000000000000 [0x36401408ac008b61c40200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000002004000004010000000000000000000000000000000000000000000 [0x4080136401338b62b00300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40000000100000000400100000000000000020000000000000000400000000880 [0x380012c02e0090202c022f87101c0301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000004000080000000000000000000000000000080000000000000040000 [0x3680131c014084f0480300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000004000000000000020000000000120000000000000020400000000800 [0x408da00835004740b8022847102c0301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000004000000000000000000000000000000000800000020000000000000 [0x408da008530d40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000100000000000100120000000000000000000800000000000000000800 [0x2c001408e0284032905302c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000100000000000000020000000000000000000000000800000000000000 [0x38001408a10ec0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000000102000000000000100000000000000000000800000000000000000800 [0x10238002364012905302c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000000100000200000000100000000000100000000800000800400000000000 [0x10238002324a414c031d03b0b80300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000000100000200000000000000000000000000000000000020000000000080 [0x38001408c90083501c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000000104000020000000000000000000000000000000000000000000000000 [0x408e0368033140100800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk19
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk19 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x40040200000000000004000000000000000000000000000000000000000000000 [0x408013d8ed2d80300800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x40002000000000000000010000000000000000000000080000000000000040080 [0x408ac048033c44f01c0300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x40000040000000020000000000000000000000002000080000000000000040000 [0xea00502184023144f0480300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40000040000000000000000000000000000000000000000000000400000004000 [0x4082e008ea0380200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000002004000000000000000000000000100000000000000000000000000000 [0xe500502368021d00100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000002004000000000000000000000000000000000000000000000000000000 [0xe5005023680200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000002000000000000000000000000000000000020000000000000000040100 [0x4080116401394120200300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000040000000000000000000000000000000000000000000000400000000000 [0xea005020b80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000040000000000000000000000000000000000000000000000000000000000 [0x1023a80200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40000040000000000000002000000100000000000000800000800000800000000 [0x408012a48c0ec033a85308c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000040000000000000000000000000000000002000000000000000000001000 [0xea00502184020300100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000040000000000000000000000000000000000000000000800000000000000 [0xea005020ec0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000040000000020000000000000000000000000000000000000000000000000 [0x1023a8023140100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000040000000000000010000000000000000000000000000000000000000000 [0x408ea2b00300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40002000000000000000000000000000000000000000000000000000000001000 [0x408013c4010300100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000040000040000000010000000002000000000000080000000000000001080 [0x3a8ac00902214023484f0080c01c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40000040000040000000000000000000000000000000080000000000000040020 [0xd20044f04802408ea0140300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000040000000080000000000000000000000000000000000000000000000020 [0x31c01408ea0140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40000200000000200000000000000400000000000000000000000000000000020 [0x324013b48e009020140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40000040002000000000000000000000000000000000000000000400040000000 [0x3a801364014082e0780300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40002000000000000000000400000000100020000000000000000000000000000 [0x1022988000cf11c40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40002000000000000000000000002000000100000000000820000000040100000 [0x102004911d04100cf111c1e0500400c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40002000000000000000000000000000000000000000000000000000000004000 [0x102004f10380200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40002000000000000000000500000000000020000000000000800000000000000 [0x102004a41c4023c4a60ec0300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x40004000000000001000000000000000000000000000000000800000000100000 [0xf2300024083b0500300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40002000000400080000000000000000000000002000000000000000000000000 [0x102004f1004d6004c71840201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40002000000000000400000000000000000000000000000000000000800000000 [0x102004be004f108c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40002000000000000004000000000000000000000000000000000000000000000 [0x408013c4012d80100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40002000000000000000010000000002000000000000000000000000000000000 [0x408ac008f12140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40002000000040000000000000000000000000000000000000000000000000020 [0x3c4d2009020140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40002000000004000000000000000000000000000000000000000000000000000 [0xf1005023380200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40004000000000000000000100000100100000000000800000000000800000000 [0xf20048c005022908000c5308c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40004000000000000000000001000000000000000000000000000000000000000 [0x102004f22700200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40004000000000000000000000000000000000000000000000000000000000000 [0x1023c80200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40004000000000000000002000000000100000000000800000000000800000000 [0x1023c8022a4800085308c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40040000000000200000000000000400000000000000000000000000000000000 [0xf600502324022380100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40004000004000001000000000000000000000000008000000000000000100000 [0xf23000215c01408da0500300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40004000004000000000000000000000000000000008000000000000000000800 [0x1023c8da00c5702c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40004000000004000000000000000000000000000000000000000000000000000 [0x408f23380300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40040000000000000000000000000000100000000000000000000000000000000 [0xf6005022000200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40004000100000020000000001000000000000000000000000000000000000800 [0x102380023c89c008c502c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40040000000004200004000000000000000000000000000000000000000000000 [0x408013d801338c92d80300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40040000000000200000000001000000000000000000000000000000000000000 [0x408c9008f62700200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40040000000000200000000000200000000000000000000000000000000000000 [0x102004f6004c92640200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40040000000040200000000001200000000000000000000000000000000000120 [0x3d801324013489c26403408080140301000] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x40200040000000000000000000000000000000000000000000800000000000000 [0x3a801408f90ec0300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x40200000000000200400000000000000000000000000000000020000000000000 [0x408f9008be004c90d40200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000000000000080100000000000040000 [0x1023e44f00c440480200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000000000000000000000000000000100 [0xf9005020200200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000000000000000000000000000000000 [0x1023e40200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40042000000000000004000000000000000000000000000000000000000000000 [0x102004f1004f62d80200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000000000000000100820400000000000 [0x1023e4020d4011103b0b80300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000000000000000000800000000000000 [0x408f90ec0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40200000000000080000000000000000000000000000000000000000000000000 [0x1023e40231c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40200000000000020000000000000000000000000000000000000000000000000 [0x1023e4023140100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40200000000000001000000001000000000000000000000000000000000000100 [0x3e4013009c009020200200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40200000000000200000000100000000000000000000000000020000000000000 [0x1023e402324a40d40300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x40200000006000000000000100000000000000000000000000000000000000080 [0x408da290033e4d901c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40200000004000000000000000000000000000000000000100000000000000000 [0x408f9368031100100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40200000002000200400000000002000000000000000000000000000000000080 [0x36401408f932491010be01c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40200000002000000000000100000000000020000000000100800000000000080 [0x3e401408a4008440ec023647101c0301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40200000004000000000100100000000000000000000800000820000000000000 [0xf900502368b00ec04290530d40300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40200000004000000000100000002000000100000000800000000000000000000 [0x3e4da009022c09100c7414c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40200002004000000000000000000000000000000000000000000000000000000 [0x39401408f93680300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 6 0x40200000106400200400100120002000000120000000800100820400000000880 [0x1074004440b8021c40700803000c9004da358012f871008b01d03500ca42844402c04010003e404, 0xc002f8c900474005022843b02c043647101c0301000358911c4021d02e0084402c0214c3501c03, 0x29003380911c4032c0740b803284440ec0b010d914c3501c04014d900502324b024404290a10d403, 0x408c9] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40200000104000000000000000000000000000000000000000800000000000800 [0x3e4e0368034083b02c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40200002004000000000000000000000100000000000000000000000000000000 [0xf939402408da2000300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000000000000000100000000000000000000000000000000 [0xfd005022000200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x40800000100000000000000000000000000000000008000000000000000000900 [0xfb0045702c02408e00200300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40240000000000000004000000002100000000000000000000000000000000000 [0xf6005023e49100cb62300200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40202000000000000004000000000000000000000000000000000000000000000 [0x102004f93c4022d80100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40202000000000000000000000000000000000000000000020000000000000000 [0x408013e4f11040300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x40800000000000001000000001000000000000000000000000000000000000000 [0x102004fb004c02700200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40800000000000000000000000000000000000000000000000000000000100000 [0xfb005020500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x40a04000004000000000000000000000000000000008000000000000000000000 [0x102004fb3c8023e4da15c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x40800040100000020000000000000000000000000000000000800000000100000 [0xfb004ea38002314014083b0500301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x40800000100000001000000000000000000000000008000000800000000000000 [0x102380023ec57008c00ec0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000000000000000000000000000000000000000000000000 [0x1023f40200400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x42000040000000000000000000000000000000000000000000000000000100100 [0xfd05002408ea0200300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000100000000000000000000000800020000000040000000 [0x3f45310403408b00780300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000000100000000000000000000800000000000800000000 [0x102290023f45308c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x42000000000000000000000000002000000000000000000820000000000100000 [0x24441009023f4470500400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x42000040000000000000000000000000000000000000000000000000000000000 [0x408fd3a80300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x42000000000400000400000400000000100000000020000000000000800000000 [0x408012f880008fd3585900ca608c0201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x42200000004000000000000000000000000000000000000000000000000100000 [0x3f4013e401408da0500300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x42004040000000000000000000000000000000000000000000800000000000000 [0xfd3a802408f20ec0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x42000040000004000000002000000000000020000000000000000000000000000 [0x408ea338033f4a91c40300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x42800000000000020000000000000000000000000000000000000000000000000 [0x102004fb004fd3140200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk20
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk20 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x800000000000000000004000000000100000000000000000020000000000000000 [0x41c012d88c1040300800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000200002000000000000000000000000000001000 [0x10700485004990300200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000002000080000000400000000000 [0x41c4f008610b80200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000000000000000000000 [0x41c0100400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x48004000000000000000000100000000000000000000000000000000000000000 [0x1023fcf22900400400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x48000040000000000000000000000100000000000000000000800000800000000 [0x1023fc022303b008ea08c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x48000000000004000000000400000000000020000000000000000000000000000 [0x102338a600cff1c40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x48006000000400000400002000000000000000000000000000800000000000000 [0x1023fc023c8d62f8033c4a90ec0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x48004000000004000000000000000000000020000000000000000000000000000 [0x1023c8ce00cff1c40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000800000020000000001000 [0x41c53008350300200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000800000000000000001000 [0x10714c020300100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000000000000000004000 [0x41c010380100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000002000000000000000000000000 [0x1071840200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000020000000000000040000000 [0x59005070780200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000400000000002000000000000400000000820 [0x610b8022380b009070140200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000100000000000000000000000000000000 [0x41c012000100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000020040000000000000000000000000 [0x1071c4021980100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000040000000000020000000000000 [0x66005070d40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000400000000000000000000000000000001000 [0x1070048e0300200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000002000000000000000000020000000000000 [0x107004850d40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000200000000000000008000000000000000000000 [0x41c9915c0300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000200000000000000000800000000000000000000 [0x990050714c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000002100100000000000800800000000040000000 [0x244800088c14c0241c470780300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000200000000000040000000000020000000000000 [0x1980141c990d40300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000100800000000000000000000000000000000000000 [0x107004a426c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000800000100000000008000100000000000000000 [0x26c012000141c571100300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000800000000000000008000000000000040000000 [0x26c57009070780200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000800000000000000000000000000000000000080 [0x1070049b01c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000800000000000000000000000000000000000000 [0x10726c0200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000800000000100000000000000000000040040000 [0x1071d01e00c9b0480200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000800000000000002020000000000000040000000 [0x26c0118459009070780200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000100000000000000000000000000000000040000000 [0xa4005070780200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000020200000000004000000000000000000000100000 [0x107264022846e0500300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000001000000000000000000000000000000000000000 [0x1072700200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000100200000000000002000080000000000000100000 [0x99005071844f00ca40500200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000010000000000000020000000800000000000000000000 [0x2b00141c7114c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000002001000000000000000000000000000000000000000 [0x107004a92700200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000400000000000000000000080000000000000000000 [0x107004a613c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000100800000000000000000000000000000040000000 [0x2909b009070780200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000010000000000000000040000000000000000000000000 [0x107004ac1980200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000004000000000000000002000000000000000000000000 [0xaa005071840200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000100000000000000000000000000000000000040000100 [0x41c012c01e0200300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000010000000400000000000000000000020000000001000 [0x41c01238012b0350300300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000010000000002000000000000000000000000000000000 [0x1072b0022140100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000100400800000000000000000000000000000000000100 [0x41c012c0a60089b0200200c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x800000000004000000000000000000000000000000000000000000000000000020 [0xda005070140200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x800000000000000080000000001000000000000000000000000000000000000000 [0x107004c72700200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000001000000400000000000000000000000000000000000000820 [0x107004c00040b004a60140201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000400002000000000000000002000080000000000000000000 [0x2f8012a40141c6113c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000400000020200000000004000008000000000000000000000 [0xbe004a11b80241c9915c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000004100000800000000000000000000000000000000040000 [0x41c012d8b00089b0480200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000001000000000200000000000000000000000000000000000000 [0xc0005072640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000400010000000000000000000000080000000000000000000 [0x41cac008be13c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000001004000000000400000020000000000000000000000000000 [0x41c0123801300b61c40300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000001004000000000000000020000000000000000000000000000 [0x41c01300b61c40300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000001004000000000000000000000000000000000000000000000 [0x107004c02d80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000800000000000000000000000000000000000000000000000a0 [0x107004c7004070140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000001004000400000000000000002000000000000000000000000 [0x41c01300012d8a61840300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000040000000000000000000000000000000000000000000000004080 [0x107004d20380201c0100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000200000000001000000000000000000000000000000000000000 [0xc9005072700200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000200000000000000000000000000000000000000000000000820 [0x3240b009070140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000200000000000000000000000000000000000000000000000000 [0x41c013240100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000040000000000000000000000000000000000000000000000000000 [0x41c013480100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000004000000004000000000000000000000000000000000000000000 [0x107004ce2a80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000400001000000000000000000000000000000000000000000000000 [0x107004d63000200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000400000000002000000000000000000008000000000000000000000 [0xd6004a90050715c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000400000000000000000000100000000008000000000000040000000 [0x3588000857005070780200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000400001000000000000000100000000000000000000000000000080 [0x41c0135880008c001c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x800000000004000000400010100000000000000002000000000000000000000000 [0xbe004da2900241cac1840300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000004000000000000000002000000000000000000000000000040000000 [0xda00491005070780200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000004000000000000000000000100020000000000000000000000000000 [0x36880009071c40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000004000000000000000000000000020002000000000000000000000020 [0x368011840141c710140300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000004000000000000000000000000000000000000000020000000004020 [0x41c01368010d40e0140300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000004000000000000000002000000000000000000000000000000000000 [0xda005072440200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000004000000000000000000002000000000000000000000000000004000 [0x10700485004da0380200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000004000000000010020000000000000000000000000000000000000000 [0x41cac008da2840200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000004000000000000400000400000000000000000000000000000000020 [0x107004da0048e004a60140201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000004000000000000400000000000000000000000000000000000000020 [0x107004da004a60140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000004000000400000400000000000000002000000000000000000000000 [0x41c01368be008a61840200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000002000000000000100000000000100000000000000000000000040000000 [0x107004e500480004b00780201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000004400000000000020000000000000000008000000000000000000000 [0x3580141ca1008da15c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000004040000000000000000000000000000000000000020000000004020 [0x41c0136801348010d40e0140301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000004000080000000000000000000000000000000000020000000000800 [0x3680141c35008c702c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000100000000000000400000000000000000020000000000000040000000 [0x10716402380a60780300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000100000000000000000000000000000002000000000000000040000000 [0x1840141ce00780300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000008000000000400000000000000000000002000000000000000000000000 [0x2f80141ce71840300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000008000000000000000000000000000000000000000000000000000000000 [0x10739c0200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000002004000000000000000000000000000000000000000000000040000000 [0xe5004da005070780200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000040000000000000000000000000000000000000000000000000000040000 [0x107004ea0480200800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk21
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk21 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x800800008100000000000000000000000000100002000080000000000000000000 [0xfb39c02380011d00141c6113c0301000] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x800040000000400000000000000000000000000000000000000000000040000000 [0x3580141cf60780300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x800002002000000000000000000000000100000000000800000000000000000000 [0x3c4e5008800050714c0200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000200000400000000002000000000000004000000000000000000000000000 [0x107004d6004ed2a4021b80101000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000040100000000000000000800000000000000000000000000000040040000 [0x41ce0078033a89b0480300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000040000000001000000400000000000000000000000000000000000000100 [0x41c013a8c0008a60200200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000040000000000000100000000000000000000020000000000000040000000 [0x107164023a8b00780300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000200000000000000010020000000000000000000000000000000000000000 [0x2b00141ced2840300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000200000000000000000100000000000000000000000000000000000000000 [0x1073b4022900100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800002000000000000004100000000000000100000000000000000000040000000 [0x41c013c4012d8012c0740780301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800002000000000000000000000800000000000000000000000000000000000000 [0xf10050726c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000200004000000000000120000000000000002000000000000000000000000 [0x368a42840341ced1840300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800002000100000000000100000000000000100000000000000000000000000100 [0xf13800241c74008b00200200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800002000100000000000100000000000000000000000000000000000000000000 [0x107004f1380022c00100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800004000000000000004010000200000000000000000000000000000000000000 [0xf22d8ac00d072640200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800004000000000000000010000000400000000000000000000000000000000000 [0x41cf22b0032380100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800004000000000000000010000000000000000040000800000000000000000000 [0xac1980241cf214c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800004000000000000000000000000000000020000000000000020000000000000 [0xf200471005070d40200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800004000000000000000012000000000000004000000000000000000000000000 [0x41c012a4013c8ac1b80300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800004000000000000000010000200000000000000000000000000000000000000 [0x3c8ac009072640200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800040000000000000000000000800000100000000000000000000000000000000 [0xf60050726c022000100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800040000000000000000000000000000000000000000000800000000000100000 [0x3d80141c470500300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800004000004000000000000020000000000004000008080000000000000000000 [0x368013c8a11b80341c5713c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800040000000000001000000000000000000000000000000000000000000100000 [0x3000141cf60500300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000000400000000000000000000000000000000000000100 [0x41cfb008a60200200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800200200000400000000002020000000000000000000000000000000000000000 [0x1073e402358013b4a92840300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800200000000000000000000000200000000000000000080000000000000000000 [0x2640141cf913c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800200000000000000000000000000000000000000000800000000000000000000 [0x41cf914c0300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800042002000000000000000000000000100100000000000800000000000000000 [0x3c4e5009073d87400c8011c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800200200000000000000000100000000000004000000000000000000000000000 [0x1073e4ed00ca41b80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800200000004000000000000100000000000004000000000000000000000000000 [0x41c013e4da008a41b80200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800240002000000000000000000002000000000000000000000000000040000000 [0x3e4e52440341cf60780300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800204200000400000000010000000000000000000000080000000000000000000 [0x3b4013c8d62b00341cf913c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800204000000400000000010000000000000000002000000000000000000000000 [0xf9005073c802358ac1840300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000000000000000000000000000000000000000000000000 [0x1073ec0200400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000000000000000000000000000080000000000000000000 [0x3380141cfb13c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800800000000000001000000000000000000000000008000000000000040000000 [0x3000115c0141cfb0780300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000000400800000000100000000000000000000040040100 [0x1073ec02298740780326c120200300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000000400000000000000000000000000000000000040000 [0x107004a6004fb0480200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000000001000000000800000000000000000000000000000040000000 [0x3000126c0141cfb0780300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800000000000001000000000000000000000000020000000000000040040000 [0x300011640141c1e008fb0480201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800800000100000000000000000000000000100002000000000000000000000000 [0xfb004e000474005071840201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000400000000000000000000000000000000000000000000000000080 [0x107004d6004fb01c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800000000004000400002000000000000100000000000000000000000001000 [0x41cfb008ce2f87400ca90300200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800800000100000000000100000000000000000000000000000000000000000100 [0x107380023ecb00200300800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x808000000004000000000000000000000000020000000080000000400000000800 [0xda005071c4020b8013fc4f02c0301000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x802002000004000000000100000000000100100000000000800000000000000000 [0x41c013f4f1008b01d0023688011c0301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800840000000000000000000100000000100000000000000000000000000000000 [0x3ec0141cf6008a42000200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800802040000000000000000000000000000100000000000000000000000040100 [0x3c40141c74008fb3a8120200400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800800040100000000000000000000000000100002000000000000000000040000 [0xe00047400507184023ecea0480301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800008100004000400000000000000000000000000000000000000000000000 [0xfb005073800239cce2f80300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800840000000000000000000100000000000000000000000000000000000100000 [0x1073ec023d8a40500300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 6 0x800802040100000001004100400800000000100002020000000000000040040100 [0x2d80241c61164032c0a61d01e010ea26c1202004014f1380023000126c74008a618402010003ec01, 0x3c4e0008c0] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x802000000000000000004000000000000000000000000800000000000000000000 [0x107004fd004b614c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x802000000000000000000000100000000000000000000000100000000000000000 [0x107004fd004a41100200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x802000000000000000000000000000000000020000000000000000000000000000 [0x107004fd1c40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x802000000000000001000000000000000000000000000000000000000000000000 [0x107004fd3000200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x808000000000000000000000000000000100000000000000000000000000000000 [0x1073fc022000100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x808000000000000000000000000000000000000000000080000000000000000000 [0x41cff13c0300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x802200000000000000000000000002100000000000000000000000000000000000 [0x3f4013e491009072300200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 6 0x802004000000000001004010000200402000020040000800000020000000001000 [0xfd3000241cf22b00323885198032d87114c03264350300301400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x808000000000000000000000000000000000020000000000000000400000000000 [0x41c71008ff0b80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x808000000000000000000000000000000000000000000080000000400000000020 [0x13c013fc2e009070140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x808000000000004000000004000000000000100000000080000000000000000000 [0x338aa1d00341cff13c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x808000000000000000400000000000000100000000000000000000000000000000 [0x41cff008be2000200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x808000000000000000000002001000000000000000000000000000000000001000 [0x1073fc022a49c0300300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x808000000000004000400000000000000000000000000000000000000000000000 [0x41cff008ce2f80200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000000000000000880 [0x10802c0201c0100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x840200000000000000000000000000100000000000000000800000000000000000 [0x1023e40241c8c11c0300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x840000000004000000000000000000000000100000000000020000000040000000 [0x102004da1040241c740780300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x808800000000004000000004000000000000100000000000000000000000000000 [0xff005073ec02338aa1d00300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x808000008000000000000000000000000000000000000000000000000000000000 [0xff0050739c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x840040000000000000000000000000000100000000000800800000000000000000 [0xf6005022000241c5311c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x840040000000000000000000000000000000100000000800020000000000100000 [0x102004f600441005071d0530500401000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000000000000000080 [0x4200101c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000000000000000000 [0x4200100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x840200000004000000000100000000000000000000000800020000000000000000 [0x41c01408da2c0033e4531040300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000000000000000800 [0x10802c0200400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000020000000800000000 [0x4204108c0300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000020000000000000 [0x420010d40100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000000000000040800 [0x120050802c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000000000000004020 [0x4200e0140300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000020000000000000000 [0x1081040200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000020000000100000 [0x420010d4010500100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000100000000000000000000000040000000 [0x108200020780100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000104000000000800800000000044000 [0x10800474004470ec021b8120380301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000100000000000000000000000000 [0x1081a00200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000100000000008000000000000000000000 [0x1082000215c0100800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk22
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk22 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x1000002000000000000000000001000400000000000000000000000000000000000 [0xf10049c005082380200c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x1000000000000040000004000000000400000000000000000000000000000000000 [0x34801420b62380300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000004000000000000000100000020000020800000000000800 [0x1082d802164011d0410083b02c0201000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000001000000000000000000000000000000000000000 [0x420012700100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000002000000000100000000000000000000000000 [0x420911a00300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000002000000000000000000000000000000000000 [0x1082440200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000400000000000000000000000000000000000 [0x1082380200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000800000000000100000000000000000000004000 [0x4200126c680380300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000800000000000000008000100000000040000000 [0x4200126c57008440780200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000004000000000000004000020000000000000000000800 [0x59005082a86e02c0400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000004000000000000000000020000000000000000000000 [0x108004aa1640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000001000002000000000000000000000000000000800 [0x9c004850050802c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000014000000000000000000020000020000000000000000 [0xaa16402420ac1040300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000010000000000000100000000000800000000000000000 [0x1082b0021d00111c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000000200000000001000000000000000000000000020000000000000 [0x1080049c004c90d40200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000080000000000000000000000000000000000000000000000000 [0x10831c0200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000001000000000000000000000000008000100000000000000000 [0x108004c0004571100200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000001000000000000000000000000000000000000000000000000 [0x420013000100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000200000000001000000000000000000000000000000000000080 [0x420c90089c01c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000200000000000000400000000000000000000000000000004100 [0x32401238014200e0200300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000040000000000000000000000000000000000000000000000100880 [0x420d20081402c0201c0100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000004000000000001000000000000000000000000000000000000000 [0x108004ce2700200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000004000000000000000000000000000000000000000000000000000 [0x1083380200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000040000000000000000000000000000000000000020000000000000 [0x108348020d40100800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x1000000000100000000000110000000000000000000000000000000000000000000 [0x38001420b02b00300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000400000000000000800000000000000000000000000000800000000 [0x420d60089b08c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000400000000000000000000000000000000000000000000000004020 [0x358014200e0140300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000040200000000001000000000000000000000000000000000004020 [0xc9004d2270024200e0140300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000040200000000000000000000000000000000000000000000000100 [0x108348c90200400400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000400000000000000800000000000000000000000000000000000000 [0x1083580226c0100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000400000000000000000000000000000000000000000000800000000 [0x420d608c0300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000004040000000000000000000000000000000000000000000000000800 [0x36801420d202c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000004000200000000000000000000000000000000000000000000000000 [0xda005083240200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000004000000000000000000000000000000000000000000000000000080 [0x420013680101c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000100000000000000000000000000000000000000000000000000000000 [0x1083800200400] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000000200000000000000000000000000000004000000000820000000000100000 [0x1081b8023b441008470500200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000040000000000000000000002000000000100000000020000000000000000 [0xea1a002420911040300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000040000000000000000000000000000000000000000020000000800000000 [0x3a8014204108c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000100400000000000000000000000000000000000000000000800000000 [0x38001420d608c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000200000000000000000000000000000000000000000000000000000000100 [0xed005080200200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000040000000000000000000002000000000100000000020000000800000000 [0x3a868009082444108c0400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000200000000000000110020000000000000000000000000800000000000000 [0xed005082c0ac00ca10ec0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000200000000000000010020000000000004000000000020000000000100000 [0x3b401420ac104032846e0500300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000200000000000000000000000000000100000020000000800000000004800 [0xed00474004590ec024200e02c0301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000200100000000000000020000000000000000020000000800000000000000 [0x108004ed38002284590ec0300c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x1008000000100000000000000100000000000000000000000020000000000000020 [0x420ff38041010a40140200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x1002000000000000000000000000000000000000000000000000000000000100000 [0x108004fd0500200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x1000040000000040000004000001000000000000000000000000000000000000020 [0x108004f6348b600c9c0140200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000040000000000000000000000000000000000000000000000000000000000000 [0x420013d80100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000002200000000000000000001000000000000000000000000000000000000100 [0x108004ed0049c004f10200201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000002000000000000004000000000000000000000000000000000000000004020 [0x3c4012d8014200e0140300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000040000000000000000000000200400000000000000000000000000000000100 [0x264014208e008f60200200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000040000000000000000000000000000000000000008000000000000000000080 [0x420013d85701c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000000000100800000000000000008000000000000000000080 [0x420013ec012900126c5701c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000000000000000000100000000000000000000000040100000 [0x420013ec800081e0500200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000000000000000000000000000000000000000000000000000 [0x420013ec0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000840000000000001000000000000000100000000008000000000000000000000 [0x420013ec0130080008f615c0201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000800000000400001000000000000000000000000000000100000000000000000 [0x42001300013ecd61100300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1008000000000000000000000000000000000000000000000020000000000000000 [0x420ff1040300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1002800000000400000000000000000000100000000000000000000000000000080 [0x420d6200033f4fb01c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1002000000000000001000000000000000000000000000000100000000040000080 [0x10800444078023f4c001c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1002000000000000000000000000000000000000000000000100000000000100080 [0x4204400814004fd01c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1002840000000000000000000100000000000000000000000100000000000000000 [0x108004fd3ec023d8a41100300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1002800000000400000000000000800000100000000000000000000000000000000 [0x108004fd26c023ecd62000300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1008000000000000000000010000000000000004000000000000000000000000000 [0x3fc01420ac1b80300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1008000000000000000000000100800000000000000000000000000000000000000 [0x420013fca426c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1008000000000000000000000000000000000000000000000800800000000044000 [0x1083fc0211c3b008120380200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1008000000100000000000000000000000000000000000000000000000000000000 [0x420ff3800300400] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x1040002200000000000000000000000000000000000000000000000000000000000 [0x108408023c4013b40100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x1040000000000004200000000000000400000000000000000000000000000000000 [0x10232402420ce2380300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1008000040000000000000000000000000000000000000000000000000800004020 [0x420ff008ea08c0e0140400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1008000000100000000004004000000000000000000020000020800000000000000 [0xff00508380b6104042a8590ec0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1008000000100000000000004020000000000100000000000000000000000000000 [0x1083fc02380a1008aa1d00200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1040000000000000000000000000200000000000000000000000000000000000000 [0x102005082640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1008000200000000000000114000000000000004000000000020000000000000000 [0xff3b4022a86e009082c0ac1040400c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1040000200000000200000000001200000000000000000000000000000000004000 [0xed005023240227001420990380301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1040000200000000000000000000000000000000000000000000000000000000100 [0x3b401421020200300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1040000000000040000000000000200000000000000000000000000000000004020 [0x102004d2005082640e0140400c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1040002000000000200000000001200000000000000000000000000000000000100 [0x3c4012709900908408c90200400c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1800000000000040000000000000000000000000000000000000020000000004020 [0x10700508348020d40e0140300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1800000000000000000000000000000000100000000000000100000000040000000 [0x1082000241c440780300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1800000000000000000000000000000000000000000000000100000000000000000 [0x421071100300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1040040200000040000000000000200000000000000000000000000000000000000 [0x102004f63b402420d22640300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1800000000000000080000000000000000000000000000000000000000000000000 [0x1070050831c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1800000000000000000000000001000000000000000000000000020000000000000 [0x1080049c005070d40200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000000000000000000000000000000 [0x42c0100400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1802000000000400000000000000000000100000000008000000000000000000000 [0x107005083588000cfd15c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1800000000004040000000000000000000000000000000000000000000000000000 [0x107004da005083480200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000000000000000000000000000800 [0x42c0102c0100800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk23
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk23 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x8000000000000004000000100000000000000000000008000000000400000000080 [0x2c02e0090b3385701c0400800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000104000000000000000000000000000000000000040000 [0x42c012c0aa0480300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000400000000000000002000000000000400000000000 [0x2980142c610b80300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000020000000000000000000000000000 [0x42c011c40100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000000008000000000400000000000 [0x42c570b80300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000000000080000000000000000000 [0x10b13c0200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000000000000000000400000004000 [0x10b0b8020380100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000002000000000000400000000000 [0x42c610b80300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000000008000000000400000004000 [0x42c570b8030380100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000400000020002000000000000000000000020 [0x2380142c61008710140200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000400000000002000000000000000000001000 [0x42c610088e0300200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000400000000000000000000000000000000020 [0x42c01238010140100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000020000000000020000000000000000000000004000 [0x10b00471004a10380200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000002000000000000000000000000000000100000 [0x910050b0500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000004000000000000000000000800000000000000000000 [0x10b004aa14c0200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000400000000100020000000000000000400000000000 [0x298011c40142c800b80300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000400000000100000000000000000000000000000020 [0x42c01298800140300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000400000000000000400000000000000000000000080 [0x42c012986a01c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000002020000000000000000000000000000400000000000 [0x2840142ca90b80300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000002000000400000000000000000000000000000000000 [0x10b2a4022380100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000100000000000000000000000000020000000000000000 [0x10b004b01040200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000004000000400000100000000080000000000000000000 [0x42c012a8740088e13c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000004000000000000000400000000000000000000000800 [0x42c012a86a02c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000100000000000000004000008000000000000000000000 [0xb00046e0050b15c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x8000000000000000020000000000000000000000000008000000000000000000000 [0x10b004c515c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000404000000000000000000002000080000000400000000000 [0x10b004be13c022d8610b80300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000004100000000000100000000000000800000000000100000 [0x10b2c0022d880008470500200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000004000400000400000000000000080000000000000000800 [0x10b004b6298022384f02c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000004000000000400100000000000080000000400000000020 [0x42c4f008b62382e00c800140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000400000000000000000000002000080000000000000000000 [0x2f80142c6113c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000400000000000000000000000000000000000000000000020 [0x10b004be0140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000001004002020000000000000000000000000000000000000000 [0xc02d80242ca92840300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000001004000000000000000020000000000000000400000000000 [0x42c011c401300b60b80300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000001000000000000000000000000008000000000000040000000 [0xc00050b15c020780100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000001400000400000000000000000000000000000000000000800 [0x42cc0008a6004be02c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000000004000000000401000000000000000000000000000000000000000 [0x42c01338a62700300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000004000000000001000000000000000000000000000000000000000 [0x42cce2700300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000004000000000000000000000000000000000000000000000000080 [0x42cce01c0300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000200000100000000000000004000000800000000000000000000 [0x2c0011b80142cc914c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000004000000000001000000000100002000000000000000000000000 [0xce2707400d0b1840200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000004000000000001000000000000002000000000000000000000000 [0x3389c0090b1840200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000004000000010000000000000020000000000000000000000000000 [0x42cce2b0031c40100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000004000000002000000400000000000000080000000000000000000 [0x3380142ca90088e13c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000004000000002000000400000000000000000000000000000000000 [0x42ca9008ce2380200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000004000000100000000000000000000000000000000000000000080 [0x2c00142cce01c0300800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x8000000040000000000004000020000000000000000000000000000000040000000 [0x42c013a8b6008a10780200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x8000000000004000000000000000000000000000000000000800000000000000000 [0x10b004da11c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8000000000002000000000000000000000000000002000000000000000000000000 [0x10b004d91840200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000040000000000000000000000000000008000000000000000040000 [0x10b004d2004570480200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000004001000000001000000000000000000000000000000000000000 [0x3380142cc02700300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000004000004002000000000000000000008000000000400000000000 [0x42ca9008ce2d8570b80400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000400000000000000000000000000000000000000000000000040800 [0x10b004d60480202c0100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000040200000004000000000000000000000000000000000000001000 [0x10b32402348aa0300300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000002000020000100001000000000000400000000000000000000000000 [0x42cb0008d93149c1a80400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000002000000000010001000000000000000000000000000000000000000 [0x3640142cac2700300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000002000000000002000000000000020000000000000000000000004000 [0x42c012a471008d90380200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000002004000000000001000000000000000008000000000400000000000 [0x3649c0090b338570b80400800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8000000002000000000000000000000100000000000000800020000000000000000 [0x42c0139401230531040300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000004000001000000000000400000000000000000000000000000000000 [0x10b004da004c02380200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000004000000404000000000400100000000000000000000000000000000 [0x42c012f80123801368b62000301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000004000000000000000000400000000002000000000000400000000000 [0x368012380142c610b80300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000004400200000000000000000000004000000000000000000000001000 [0xda0050b3246e00cd60300200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000004000200000000000000000000000000008000000000000000000000 [0x3680142cc915c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000000008100000000400000000000000000000000000000000000000000000000 [0x10b004e7004e02f80200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000008000004000000004000000000000000000000000000000000000000000 [0x42c0139cce2a80300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000008000000000000002000000400000000002000000000000000000000000 [0x39c012380142ca91840300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000040000000000000000000000000000020000000000000000000040000000 [0x10b00471004ea0780200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x8000040000000000000000000000000000000000000000000000000000000000000 [0x10b3d80200400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8000002000000000000000000000000000000004400000000000000000000000000 [0x42cf10086e1a80200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000200000000000000000400000000000000400000000000000400000000000 [0x42c01298013b46a0b80300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000000200000000000000000000000000000000000000000000000000000000080 [0xed0050b01c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000040000004000004000021000000000000000000000000000000000000000 [0xb60050b284023a8ce2700300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000200000000000000100000000000000000000000000000000000000000000 [0x42ced2c00300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000200000000000000000400000000000000402000000000000400000000000 [0x10b004a6004ed1a8610b80400c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000002000004400200000000000000000000000000000000000000000000040000 [0x10b3c402368d6008c90480200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000002000004000000004000000000000100000000000000000000000000000000 [0x10b3c402368b62000300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000002000000000000000100000000000000000400000000000000000000001000 [0x3c40142cb00086a0300200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000002002000000000004000000002000000000000000000800000000000000000 [0x10b3c40239491008b611c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8000040200000000000000100000000000000000400008000000000000000000000 [0x2c06a0090b3d8ed15c0400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000040000000000000000100000000000000100000000000000000000000000000 [0x42c013d8b01d00300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000040000000000000000100000000000000000400008000000000000000000000 [0xb01a80242cf615c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000040000000000000000100000000000000000000000000000000000000000000 [0x42cf62c00300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000040000000040000000100000000000000000000000000000000000000000800 [0x10b2c0023d8d202c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000040000000040000000000000000000000000000000800000000000000000000 [0x3d8d20090b14c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8000200000000000000000000000000000000000000000000000000000000000000 [0x10b3e40200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 6 0x8000040200002004020000100401000000000000402008000000000400000000080 [0x10b3d8023b4d92c06a1842e018ce314a62705701c0600c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000040200000004020000100000000000000000000000000000000000000000000 [0x42cf63b4ce010c52c00200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000200000000000000004000000000000000100000000000000000000040000000 [0x42cf9008b6004740780200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk24
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk24 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x8800000000000000000000000000000000000100000000000000000000000000000 [0x10b005071d00200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x8008000000000000000000004000000000000000000000000000000000000001000 [0x42cff008aa0300200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x8002000000000400000000000000000000000004400000800000000000000040000 [0x42c0135853008fd1b86a0480400c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8002000000000000000000000000000000000000000008000000000000000000000 [0x42cfd15c0300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000800000000000000400004000000000000000000000000000000000000001000 [0x42c013ecbe008aa0300200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8000800000000000000000000000000000000000000000080000000000000000000 [0x10b004fb13c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000800000000000000000000000000000000000000000000000000000000000000 [0x42c013ec0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000800008000000000000002000000000000100000000000000000000000000000 [0x3ece70090b2a4021d00100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000800000000004000400000001000000000000000000000000000000000000000 [0x42c013ec01338be2700300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8002000000000000000000004000000000000000000008000000000000000041000 [0x42cfd008aa15c120300400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8002000000000000000000002000000000000000000000000000000000000004000 [0x42ca9008fd0380200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8002000000000000000000000000000000100100000000800800000000000000000 [0x10b200021d0013f45311c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8002000000000004001000002000000000000000000000000000000000000000000 [0x338013000142cfd2a40300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8002000000000000000004000000000000000000000000000000000400000000000 [0x42cfd008b60b80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8002042000004000000000100000000000000000000000800000000000000000000 [0x3c4013d8da2c00342cfd14c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8002002000004000000000000000000000000000000000000000000000000000800 [0x42c013c4da008fd02c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8002002000000000000000000000000000000000000000000000000000000000000 [0x42cfd3c40300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8002000040000004000000000021000000000000000000000000000000000004000 [0x42cfd008ea3389c00ca10380200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8002040000004000000000100000000100000000000000000800000000000000000 [0x3f40142cf62c0033688c11c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8002040000004000000000100000000000000000000000000000000000000000000 [0x10b3f4023d8da2c00300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8008000000000000000000000000000000000020000000000000000000000000000 [0x10b004ff1c40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8002202002000000000004000000000000000000000000000000000000000100000 [0xfd0050b3e4022d8013c4e50500301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8002200002000000000000000000000100000000000000000000000000000000000 [0x42cfd008f9394022300100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8008000000000000000000004000000000000000000000000000000000000000000 [0x10b3fc022a80100800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x8008000000100000000400000000000400000000000000000000000000000000000 [0x42cff008be004e02380200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8008000000000400000000000000000000000000000000000000000000000000000 [0x10b004ff3580200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8008000000000000200000000000000000000000000008800000000000000000000 [0x3fc0115c0142cc914c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8008000000000000000404000000000000100000002000000000000000000000000 [0x10b3fc022f8012d8801840300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8008000000000000000004000000000000000000000000080000000000000000000 [0x2d80142cff13c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8008000000000040000000000000000000000000000000800000000000000000000 [0x3480142cff14c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8008000000000004000000000001000000000000000000080000000000000001000 [0x42cff13c033389c0300300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8008000000000440200000004000000000000000000000000000000000000001000 [0x3fcd60090b32402348aa0300300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8008000000000440000000104000000000000000000000000000000000000040000 [0x42cff008d6348022c0aa0480300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8008000000000440000000000000000000000000400000000000000000000001800 [0x42cff008d6348021a80c02c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8008000000004000000000000000000000000000000000000000000000000000800 [0x10b004da004ff02c0200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x8040000000000004000004010000000000000000000000000000000000000000000 [0x10b40802338b62b00300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 6 0x800a042000004440200000104000000000000004400008800000000000000041800 [0x10b3c4023d8da2c0033fcfd35853010c91b86a04804348aa15c0c02c0501400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8008002000000040000000000000000000000000000000000000000000000001000 [0x10b3fcf100cd20300200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8008000008000000000000006000000000000100000000000000000000000001000 [0x10b004e7004ff1d0022a8a90300301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8040000000000000000000100000000100000000000000800000000000000000000 [0x10b408b000c8c14c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8040000000000000000000010020000000000020000000000000000400040000000 [0x42cac008a11c4024082e0780300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x8040002000000000000000000000000000100000000000000020000000040100000 [0x42d0200880104023c41e0500300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8040000040000000000000002000000000000000000000000000000000000000000 [0x42d02008ea2a40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8040000002000000000000000000000000000000000000000000000000000100000 [0x42d02008e50500200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8042000000000000000004000000000000000000000000000000000000040000000 [0x10b408fd00cb60780200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000020000000000020000000000000000400000000000 [0x434a11c4030b80100800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x8808000000000000001004000000000000100000000000000000000000000000000 [0x10b005073fc02300b62000300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8800000000100000000400000001000400000000000000080000000000000001000 [0x42c0141c012f89c13c033808e0300301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8800000000000000000400000000000400000000000000080000000000000000000 [0x10b00507004be0048e13c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8800000000000000000004000000000000000000000000000000000000000000020 [0x10b004b6005070140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8800000000000000000000000000002000000000000000000000000000040000000 [0x10b00491005070780200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8800000000000004000000004000000000000000000000000000000000000000000 [0x10b00507004ce2a80200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8800000000000000001000000000000000000000000000000000000400000000000 [0x41c0142cc00b80300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 7 0x8800a062481044000010041024018001020001001420200008200204008400401a0 [0x184350104108c1200ca6198470200501405380a9008740d42300ca611c080140400c0039c013c808, 0x190726c5901404014ea39cc0230042709b1d00501002000ed004f13e4ea380032c0851d0032a48c, 0x16405368d610423048052986811c1e014050140042cea00474004c02d8b0184043ece73589c23012, 0x2d8021d001358b0164032986111c350109b230680480801405000f93ecea2d8031d00141ce726c8c, 0x8740d42300c02000fb004e039cc00089c2307400cea26c6808c04298660200701405010003b4c0, 0xcd6184410b804010003a8c00049c1d00239cb0230611640508c12008851a03501c050140530061, 0x1d03508c0400c003eca9004a6004da2144108c04048080080400107008c01d00121459008a611c35, 0x1980801c0501406368012a459008851d04108c04298470d41e0109b0480800c052a401368a60089b, 0x1072709b1d00439cb021459010a9230610d4043ecb61a0470b81e018da3584108c12014a6] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x8800200000000000000004000000002100100000000000000000000000000000000 [0x10b005073e4022d88c008912000201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8800002002000000000000100000000000000000000000000000000000000000000 [0x41c013c4e50090b2c00200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8808000000000000000400000000000400000000002000080000000000000000000 [0x10b3fc022f8012380141c6113c0301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8808000000000000000000002000000000000000000000000000000000000000000 [0x41cff0090b2a40200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000000000000000000000020000000800000000040000 [0x434590083b0480200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000000000000000000000000000000000000000000800 [0x10d02c0200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000000000000000000000000000000000000000000000 [0x4340100400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8840000000000000000004100000002000000000000000000800000000000000000 [0x10b00507005022c09100cb611c0201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000000000000000000000020000000000000000040000 [0x10d164020480100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000000000000000000000000080100000000000000000 [0x10d13c021100100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000001000000000000002000000000000000000001000 [0x434610089c0300200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000001000000000000000000000000000000000000000 [0x434012700100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000000800000000000000000000000000000000000000 [0x10d26c0200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000001000000000100000000000000000000000000000 [0x10d0049c1d00200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000010020000000000000000000000000000000000044000 [0x434012b001284120380300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000004001000000000000000000000000000000000000000 [0x434012a8012700100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000400000000000000000020000000000000000000080 [0x43459008a601c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000021000000000000000000000000000000000000020 [0x434a10089c0140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000000020000000000104000020000000000000000100000 [0x10d004741b802284590500300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000004000000400000000002000000000000000000000000 [0x2a88e0090d1840200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000002000000000000000000000080000000000000000000 [0xa90050d13c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000010000000000000000000000000000000400040000000 [0x10d004ac0042e0780200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000004020000000000000000000000000000000800000000 [0x2a801434a108c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000004020000000000000000000000000000000000000000 [0x10d004aa2840200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000010000800000000000500000000000000000000100000 [0xac0050d26c6800c6a0500200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000004010020000000000000000000000000000000000004000 [0x434012d8ac008a10380200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000110000000000000100000000000000000000000004800 [0x10d004b01d0022b00e02c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000104000000000000004000000000020800000000004000 [0x434b0008aa1b83b00c410380200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000000100000000002000000000000000000000000000000000 [0x10d004b02140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000004000001000000000020000008000000000000000000000 [0x434012d8012707115c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000004000000000000000000000000000000800000000040000 [0x10d004b60043b0480200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000400000000000002000000000000000000000000000040000 [0x10d004be214020480100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000400000000000000000100002000000000000000000001000 [0x1d00143461008be0300200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000400000000000000000000000000000000000000000000000 [0x434012f80100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000000400000001000000000100000000000000000000000000000 [0x434012f89c1d00300800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk25
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk25 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x20000000000100000000000004000000000000000002000000000000000000000000 [0x380aa0090d1840200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x20000000000000040001000000000000000000000000008000000000400800000000 [0x348013000115c2e0090d08c0201000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x20000000000000000200000000400000000000000100000000000000000000000080 [0x10d324022986801c0300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20000000000000000021000000000000000000000000000000000000000000000000 [0x10d314023000100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000001000000001000000000000000008000000000000000000000 [0x10d004c00049c15c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000001000000000000400000000000020000000000000000000000 [0x3008e0090d1640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000001000000000000000000020000000000000000400000000000 [0x43471008c00b80200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000020000000000000000000000000000000000000000000000000 [0x10d3140200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000001000000400000000000000000000000000000000000100000 [0x10d004c0004a60500200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000200000000000000000000000000000000000000000000004000 [0x10d324020380100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000080000000000000000000000000020000000000000000000000 [0x10d004c71640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000080000000000000000000000000000000100000000000000000 [0x10d004c71100200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000200000000000000400000000000000000000000000000004000 [0x10d32402238010380100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000200000000000000400000000000000000000000000000000080 [0x10d324022380101c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20000000000000004000000010020000000000000000000000000000000000004000 [0x43401338ac008a10380200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000004000000000000000000000020000000000000000000000000000 [0xce0050d1c40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000000200004000000000000000000000000000000000000000004000 [0x434c9008b60380200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000000200000010000800000000000000000000000000000000100080 [0x10d324022b0140089b01c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000004000000000001000400000000000000000000000000000000000 [0x10d0049c004ce2380200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000004000000000000000400000000000000000000000000000000000 [0x10d004ce2380200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000040000000000000200000000000000000080000000000000000000 [0x43499008d213c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000040000000000000200000000000000000000000000000000000000 [0x10d004d22640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000040000000000000000000000000000000000000000400000000000 [0x43401348010b80100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000040000000100000000000000000000000000000000000000000000 [0x10d004d22c00200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x20000000000004000000000000000000000000000000000000000800000000000000 [0x434da0ec0300400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20000000000002000000004002020000000000000000000000000000400000000000 [0xb60050d28402364a90b80300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000044000000000000000400000000000000000000000000000004020 [0x43401348013388e0080e0140201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000000040021000000000000000000000000000000000000000000000000 [0xd20050d314023000100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000000040020000000000000000000000000000000000000000000000000 [0xd20050d3140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000002000000000100000000000000000000000080000000000000000000 [0x36401434b013c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000002000000000002020000000000000000000000000000000040000000 [0xd90050d2a4a10780400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000004000000000000000000000000000000000000000000000000000080 [0x10d3680201c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000002000001004002000000000000020000000000000000000000004000 [0x43401364a91c403300b60380300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000002000000400000000000002000000000000000000000000000000020 [0x43401364012f8850140300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000004000000000000000000000000000000000000000000000000040000 [0x10d004da0480200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20000000000004000000000004000000000000000000000000000000000000000020 [0xda004aa0050d0140200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000004000000000000020000000000000000000000000000000000000080 [0x434da2840301c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000004000000000000000000000100000000000080000000000000000000 [0x368800090d13c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000004000000000000000000000100000000000000000000000000000100 [0x434da200030200100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000004000000000002000000000100000000000000000000000000040000 [0x10d2a48000cda0480200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000004000000000002000000000000000000020000000000000000000000 [0x36801434a91640300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000004040020000000020000000000000000008000000000000800000000 [0x34801314570090d368a108c0400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000004040000000000020000000000000000000000000000000000000020 [0x3680134801434a10140300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000004000001000004000000000000000000000000000000400800000000 [0xaa004c00b802434da08c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000100000000000000000000000000000000000000000800000000100800 [0x43401380010ec1402c0300c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x20000000200000000000004000000000000000004000000000020000000000004000 [0xed0050d1b8022d8410380300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x20000000040000000000000012001000000000020000000000000000000040000000 [0x10d004ac0049c1c4023a8a90780301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20000000008000000000000000400800000000000100000000000000000000004000 [0xe70050d2980226c680380300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000104000000000000000000000000000000000000000000000000000000 [0x10d004e03680200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000000100000000000104020000000000000000000000020000000000000800 [0x10d004e0004b0104022a8a102c0301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000000100000000000010000000000000000000000000000000000000000800 [0x10d004e0004ac02c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000002004000000000000000000000000000000000000000000000000000000 [0xe50050d3680200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000002000000001000000001000000000000000008000000000000000000000 [0x43401394c00089c15c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000000008000000200000010000000400000000000000000000000000000000000 [0x10d004e7004c92b0022380101000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000008000000081000000000000000000000000000000000000000000004000 [0x4340139cc7008c00380200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000008000000000000010000000000000000000000000000000000000004000 [0x10d004e7004ac0380200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000040000000000000010000000000000000000008000000000000040000000 [0x434012b057008ea0780200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20000000040002000001000000000000000000000000000000000000000000000000 [0x10d004ea004d93000200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000040000000001000004000000000000000000008000000000000800000000 [0x43401300012a857008ea08c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000040000000001000000021000000000000000008000000000400000000000 [0x434a1008ea3009c00c570b80200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000040000000001000000000000000000000000008000000000000000000000 [0x10d004c0004ea15c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000040000040001000000000000000000000000000000000000000000000020 [0x43401348013a8c00140300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000040000040000000100000200000000000000000000000000000000000000 [0x10d2c0023a8d22640300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000000042000040000000004000000000000000000000000000000000000000080 [0x10d004d22a8023a8e501c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000040104000000000000001000000000000000000000000800000000100800 [0x43401380013a8da270030ec1402c0301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000040004000000000000001000000000000000000000000000000000000000 [0x434013a8da2700300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000200000000000000000000000000000000000000000000000000000000000 [0x10d3b40200400] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x20000004000000000000000000000000000000000000000000000000000000000800 [0xf20050d02c0200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20000000240000000001000000000000000000000000000000000000000000000000 [0x434ed008ea3000200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000200000040000004000000000000000000000000000000000000000004000 [0x10d3b402348b60380300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000000200000040000000000000200000000000000000000000000000000000020 [0x3b40134801434990140300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000200000040000000000000000400000000000000000000000000000000000 [0x10d004d2004ed2380200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000000200100000000000014000000000000000000000000000000000000100000 [0x10d3b4022a801380ac0500300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000200002040001000000000000000000000000000000000000000000000000 [0x434ed008d2004d93000200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000002000000004200004000000000400000000000000000000000000000000000 [0xf10050d32402338b62380300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000002000000000000000000001000000000000000000000000000000000000120 [0x10d004f10049c004080140201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000000240000040000000000000000002000000000000080000000000000000000 [0x434013a8013b485008d213c0201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000002200000000000000000001000000000000000000000000000000000000000 [0xf10050d3b4022700100c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20000004000104000020000000000000000000000000008000000000000000000000 [0xf2004e036802434c515c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000004000000040000000000000000000000000000000000000000000000000000 [0x434013c8013480100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000004000000000020000000000000000000000000000000000000000000000000 [0xf20050d3140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000004000000000000000000020000000000000000000000000000400800000000 [0xf20b802434a108c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000004000004000020000000000000000000000000008000000000000000000000 [0xf236802434c515c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000004000000040020000000000000000000000000000000000000000000000080 [0x10d004f2004d2004c501c0201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000040000000000200000000000000000000000000000000000000000000000020 [0xf6004c90050d0140200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000004040004000021000000001000000000000000008000000000000000000000 [0x434013c8da008ea300023149c15c0301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000004040000000000000000000000000000000000000000000000000000000800 [0xf2004ea0050d02c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000040000000000200000000000000400000000000000000000000000000000020 [0xf6004c90048e0050d0140201000] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk26
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk26 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x20002000000002000000000000021000000000000000000000000000000000000000 [0x3f401434a1008d92700200c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x20000800000000000001000000000000000000000000000000000000000000000000 [0x10d3ec023000100800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x20000200000000000000000100000000000000000000000000000000000000000020 [0x2c001434f90140300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20000044040000040000000000000000000000000000000000000000000800000000 [0x434013c8013d8d2008ea08c0201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000044000000000000000000001000000000000000008000000000000000000080 [0x10d004f2004f62705701c0400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000040040000000000000000000000000000000000008000000000000000000020 [0x10d3d85700cea0140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000040000000040000000000001000000000000000000000000000000000000020 [0x434013d8d20089c0140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000044002000000000000000000000000000000000000000000000400000000020 [0x10d004f63c82e00ce50140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000044000000000020000000020000000000000000000000000000400000000000 [0xc50050d284023d8f20b80300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000200000000000000000000000000000000000000000000000000000000040000 [0x10d3e4020480100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000200000000000000000000000000000000000000000000000000000000000020 [0x434f90140300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 6 0x200000440420040400210000040210000000000000000080000000004008000000a0 [0x1c0501405394013a8d22a8570110d314230140400c003c8e5004ea2a802314230140300c003d802, 0xc5004d22a802394570b803434da28423010ea3009c] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000200000000000000000000000000000100000000020000000000000000000000 [0xf9004800050d1640200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000200000000000000000000000000000000000000000080000000000000040000 [0x434f90084f0480200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20000204000100000000000000000000000000000000000000000000000000000000 [0x10d004f2004f93800200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000200000002040000400000000000000000000000000000000000000000000000 [0x10d004d9004f9348022f80101000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000200000000040000000000000200000000000000000000000000000000000000 [0x434f9008d22640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000200000000000001000000001000000000000000008000000000000000100000 [0xc00050d3e45700c9c0500200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000204000000000000000000001000000000000000008000000000000000000000 [0x434013c8013e49c15c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000200002000000000000000000000000000000000000000000000000000000000 [0x10d004f93940200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000800000000000000000010400000400000000000000000000000000000004000 [0x10d3ec02238012b0a60380300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000800000000000000000000000000400000000400000000000000000000000000 [0x434fb0088e1a80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000204000100000000000000000000000000000000000000000000000000000800 [0x3c8013e4e00090d02c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000800000000000000400000000000000000000000000080000000000000000000 [0x434013ecbe13c0300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x20000800000100000000400000000000000000100000000080000000000000000000 [0x43401380011d0013ecbe13c0301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20000800000000040000000000000000000000000000000000000000000000040020 [0x3480104801434fb0140300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000800000000000020000000000000000000000000000000000000000000000000 [0xfb0050d3140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000800000000000001000000000000000000000100020000000000000000000000 [0xc01a002434fb1640300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000800000000000001000000000000000000000000008000000800000000000000 [0x10d3ec5700cc00ec0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000800000000004000000000000000400000000002000000000000000000001000 [0xfb0050d184023388e0300300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000800000000000200000010000800000000000000000000000000000000000000 [0x3ec012b001434c926c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20000800000004000001000000000000000000000000000000000000000000000000 [0xfb0050d368023000100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000800000004000000000000000000000000000000000000000000000000000000 [0xfb0050d3680200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000800000000040001000000000200000000000000000000000000000000040000 [0x434013000134899008fb0480201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20000800000100000000000000001000000000000000000000000000000000000000 [0x10d004e0004fb2700200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20002000000000000000000000000800000000000400020000000000000000100000 [0x10d26c021a8013f4590500300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000a00040000000001000000000000000000000000000000000000000000000000 [0x10d3ecf900cea3000200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20000800200000000001400000000000002000000000000080000000000000000000 [0x10d004c0004ed214023ecbe13c0301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20000800040100000000000000000000000000000000008000000800000000000000 [0xe0004ea15c02434fb0ec0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20002000000000000000000000000000000000000400000000000000000000000000 [0x10d004fd1a80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20002000000000000000000000000000000000000000000000000000000000000000 [0x434013f40100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20002000000000000001000010000000000000000000000000000000000000004000 [0x434013f4c0008ac0380200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20002000000000000000000000020000000000020000008000000000000000000000 [0x10d284023f47115c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20002000000000000000000000001000000000000000000000000000000000100100 [0x10d004fd0049c050020200101000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20002000000000004000000000000000000000000000000000000000000000000000 [0x10d004fd3380200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x20040000000000004000004000001000000000000000000000000000000000004000 [0x43401408013389c008b60380201000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x20008000200000000000000004000000000000100000000000000000000000000000 [0x10d3fced00caa1d00200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20008000000000000000000002000000400000000002000000000000000000000000 [0x3fc0123801434a91840300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20002800000000000001000000000000000000000000000000000000000000100000 [0x434fb008c0004fd0500200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20002004000000000020000000000000000000000000000000000800000000100800 [0x10d004f2004fd314020ec1402c0301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20002000000104000020000000000000000000000000008000000800000000000100 [0x43401380da008fd3145700c3b0200201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20008000000000000000000000000000000000004000000000000000000000000000 [0xff0050d1b80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20008000000000000000000000000000000000000000020000000000000000000000 [0x434ff1640300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20008000000000000200000000000800400000000400000000000000000000000000 [0xff0050d3249b00c8e1a80200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20008000000000000080000000400000400000000400000000000000000000000000 [0x10d004ff31c022988e1a80300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20008000000000000000000010000000000000000000020000000000000000104000 [0x434ff008ac164140380400800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20008000000100000000000004000000000000100000000000000000000000000000 [0x434013fce0008aa1d00200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20008000000000004000000000000000000000000000000080000000000000000000 [0x33801434ff13c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20040000000000000000000000000000000000000000000000000000000000000100 [0x10d005020200200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20008800008000000001000000000000000000000400000000000000000000000000 [0x10d3fc023ece7008c01a80200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20008800008000000000400004000000000000100000000080000000000000000000 [0x434ff008e7004aa1d0023ecbe13c0301000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20008800008000000000000000000000400000000000000000000000000000000000 [0x434ff008fb39c022380100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 6 0x2000a800008000000281000010400800400000000500020000000000000000104080 [0x2986801c03010ac0048e1a802298680380300c0039cc92b002238012986a0380300c003ec023fc01, 0x10d3ec0239cc9008fd3008e1a8042b0a6164140380531c9b1a00701005324ac0088e0046a03802] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x2000a000000000000000000000000000000000000000000000000000000000100080 [0x434013fc14008fd01c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20040000000000000000000000001000000000000000000000000000000000000100 [0x10d0049c005020200200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20040000000000000000000000000000000000000000000000000000000000004120 [0x4340140801038080140300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20040000000000000000000000000000000000000000000000000000000000004000 [0x43401408010380100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20040000000000000000000002000000000000000000000000000000000000000000 [0x1020050d2a40200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x20042000040000000001000000001000000000000000008000000000000000000000 [0x10d00502004fd300023a89c15c0301000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20040200000000000020000000000000000000000000000000000000000000000000 [0x408f90090d3140200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20040000040100000000000000000000000000000000000000000000000000100000 [0x434013a801408e00500300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20040000002000000000000000000000000000000000000080000000000000000000 [0x10d00502004e513c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20040000000000040200000000000200400000000000000000000000000000000000 [0x4340140801348c9264032380101000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20040200000000000000000002000000000000000000000000000000000000000000 [0x40801434f92a40300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20040000200000040200000000000000000000000000000000000000000000000000 [0x40801434ed008d23240200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x20042000000000000000000000020000000000000000000000000000000040000000 [0x434013f401408a10780300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20040200000004000000000000000000000000000000000000000800000000000100 [0x434f9368034083b0200300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20040200000004000000000000000000000000000000000000000000000000000100 [0x10d3e4da00d020200200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20042000000100000000000000000000000000000000000000000000000000000900 [0x10d004fd02c02408e00200300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x20800000008000000000000004000000000000000000000000000000000000001000 [0x4340141c0139caa0300300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20800000000100000000000002000000000000000000000000000000000000000000 [0x10d00507004e02a40200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20800000000100000000000000000000000000100000000000000000000000000000 [0x10d004e0005071d00200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 6 0x20042a04040104000021000000001000000000000000008000000800000000100900 [0x3a8da27057014fd3141402c043ec3b02003014fd004f23000227014009023a8e0020040100043401, 0x102380023c8c0008f9] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x20800000008000000000000002000000000000000000000000000000000000000000 [0x41ce70090d2a40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20800000000100000000000002001000000000000000000000000000000000000000 [0x4340141ce0008a92700200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x21000000000000000000000000020000000000104000020000000000000000000000 [0x108004741b802434a11640300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x20800800000000004000000000000000400000000000000000000000000000001000 [0x10d005073ec023388e0300300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x20800000008100000000000000000000400000000002000000000000000000000000 [0x10d004e02380241ce71840300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x21000000000000000000004000000000000000004000000000000000000000040000 [0x43401420b60086e0480200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk27
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk27 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000100000000000800000000000040000 [0x7400447005130480200c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x28000000000100000000000004000000000000000000000080000000000000001000 [0x4350b13c03380aa0300300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x21008000000100000000004000000000000000000000020000800000000000000000 [0x43401420e02d8033fc5911c0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x21000000200000000000004000000000000000000000000000000000000000004000 [0x10d3b402420b60380300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x21000000000100000000000100020000000000100000000000800800000000000000 [0x108004e0284022c074008470ec020110800474004e011c0200c0043401] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x21000000000000044000000000000200000000000000000000000000000000000000 [0x10d33802420d22640300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x21000000000000040000004000000000000000000000000000000000000000000000 [0x43401420d22d80300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x21000000200000000000000004000000000000000000020000820000000000000000 [0x10d00508004aa1644700ced1040201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x21000000200000000000000000000000400000000000000000000000000000000000 [0x10d00508004ed2380200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x21000040000000000200004000001000000000000000000000000000000000000000 [0x10d00508324b600cf62700200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x21000002000000040000000000000000000000000000000000000000000000000100 [0x43401420013c4d20200300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x21000002000000000000004000000000000000000000000000000000000000000000 [0x10d004f1005082d80200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x21008000000000000000000000000000000000000000000000020800000000100800 [0x43401420ff104030ec1402c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x21000042000000000000000000000000000000000000000000000000000000000000 [0x10d00508004f63c40200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x28000000000000004000000002001000000000000000000000000000000000000000 [0x10d3380242ca92700300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x28000000000000000000000000000000000000000000000000000000400000000000 [0x10d0050b0b80200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 7 0x2104aa440481040400a1404000001002400000020440028000100800400000140900 [0x27071010c02386600cc51645711004014d2004c02d80239cc72f89c0108e11002010004340140807, 0x3c8fb3e4d200ce72f86600cc52d88e15c042706a1103b04805010003fcfb348023d8c72d80339cbe, 0x3a88e15c043f4c51c41402c051101202003014ea39cd200cfd3808e05004110120200300c0043401, 0x3e508004c02386600cc73145900cfd348911c40b014fb1102e0200401400368e73480238066008f9, 0x1a8022445900803000f6004ea420be008c02d80231c59008fd314710500b014f6110120200401400, 0x1a8440b81201005000d2434c5008be005082447100c591102e00cc71a83b0500b01405420be008c5, 0x16457010fd3148e1a81402c063d8440ec2e048080180643401380be008c02386600cc73145905004, 0x420e031cb6010e72f89c1c4043009119803434fb] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 6 0x21040042200000044200004000001200400000000000000000000000000000004120 [0x3489c264033b4ce2d88e011080380801404015020049c005082d88e00cf13480e020040100043401, 0x3d8f10090232402] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x28000000000000000001000000000000000000000000008000000000400040000000 [0xc00050d42c5700c2e0780200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x28000000000000000000004000000000000000000000008000000000000040004000 [0x4350b15c032d81e0380300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x28000000000002000000004000000000000000000000000000000000000040000000 [0x4350b008d9004b60780200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x28000000000000004000400002000000400000000000000000000000000000000000 [0xbe0050d42ca900cce2380200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x28000000000000004000004002000000000000000000000000000000000000000000 [0xce2d8024350b2a40300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x28000000000100000000000000000000000000000000000080000000000000000000 [0x380014350b13c0300800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000000000000000040000000 [0x44c010780100800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 6 0x28042000040002004001004012021000000000020000008000000000400040004000 [0x2a49c1c404338b615c2e010a10780e00c05408fd0089c004d93002e00cea2d8ac038040100043401, 0x10b3f4c000d023a8ac00cd9] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x28008000000000000000000000000000400000000002000000000000000000001000 [0xff0050d42c6100c8e0300200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x28000000040000000000000010000000000000000000000000000000000000004000 [0x10d42c023a8ac0380300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x28000000008000000000000000000000000000100000000000000000000000000000 [0x10d42c0239c011d00100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x28040000040000000000000010000000000000000000000000000000000000000000 [0x10d42c02408ea2b00300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x28008000000100000000400000000000000000000002000000000000000000000000 [0xff004e02f8024350b1840300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000000000000000000000000 [0x44c0100400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 6 0x28808800008100004000400006001000400000100002000080000000000000001000 [0x10053ece72f89c010ce2a88e00ca91840200c003fd0739c02380aa238032f89c1d00300c0043402, 0xfb39c0242ce02a4032f89c1d00341c6113c03338aa2380c] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x28800800000000000000000000000000000000000000000000000000000000000000 [0x4350b009073ec0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000000000000000000000080 [0x44c0101c0100800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000008000000000000000000000 [0x11315c0200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000080000000000000000000 [0x44c0113c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000000820000000000000000 [0x47005131040200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000000000000400000001000 [0x1130042e0300200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000800000000000000001000 [0x11314c020300100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000000000800000000000000000000 [0x11314c0200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000004002000000000000000000000000 [0x1131b8021840100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000002000080000000000000100000 [0x1130046113c020500100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000000002000080000000000000000020 [0x1844f009130140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000000100000000000000000000000040000 [0x74005130480200800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000400000400000400000000000000000000000000000000800 [0x44c012f8a60088e02c0200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000002400000000000000000020000000000000000000000 [0x44ca9008a61640200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000001000000000000000000000000020000000100000 [0x44c350089c0500200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000400000020002000000000000000000000000 [0x8e005131c4021840100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000002000000000000000000000000000000000 [0x1132140200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000000000100000000008000000000000040000000 [0x800051315c020780100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000800000000000000000000000000000800000000 [0x1130049b08c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000000002000000000000000000020000000000000000 [0x113004911040200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000100000000000000000000000000000000000000000 [0x1132900200400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000020000000000100000000000000800000000004800 [0x113004740ec022840e02c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000020000000000000000000000020000000000000800 [0x1040144ca102c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000000400000000100000002000080000000000000000000 [0x113200022986113c0300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000004100000000000000100000000000820000000000100000 [0x44cb6008b01d04100c470500200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000100000000000000000000020000800000000000000000 [0x113004b00045911c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000010000200000000004000000000000000000000000000 [0x44cac008991b80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000000010000000000000000000000000000000000000040000 [0x44cac0480300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000004000020000000000000000020000000000000000000000 [0x2d80144ca11640300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000004000000000000000020000020000000000000000001020 [0xb61c4020300144c590140300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000400000000000002000000000000000000000000000000000 [0x113004be2140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000400000000000000000000000008000000000000000000000 [0xbe0051315c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000400000000000000000000000000080000000000000000020 [0x1130044f004be0140200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000400000000000400000000000000080000000000000000000 [0x113004be0048e13c0200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x800000000000000000080000000000000000000000000000000000000000000100000 [0x113004c70500200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000000001000000400000000000000000000000000000000000000000 [0x44c01300012980100c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000001000000000000400000000000000000000000000000000000 [0x113004c02380200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000001000000000000002000000000000000000000000000000000 [0xc0005132140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000000400100000200002000000000000080000000000000040000 [0x113004be00499214022c04f0480301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000001000000100000000000000000008000000000000000100000 [0x3000144c57008a40500200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000001000000000000400000000000000000000000400000000000 [0x44c013008e0b80300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000020000000000000000000000000000080000000000000000000 [0x113004c513c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000001400000000000000000000000000080000000000000000020 [0x44c013004f008be0140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000001004000000000000000020000000000000000000000000020 [0x1132d802300710140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000020000000000000002000000002000000000000000000001000 [0x44c85008c5184020300100c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000004000400002400000000000000000000000000000000800000000 [0xce2f80244ca9008a608c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000000280000000001000000000000000000000000000000000000000 [0x113004c9004c72700200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000000200000000000000000000000000000000000000000000000020 [0xc9005130140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000080000000000000000000000002000080000000000000001000 [0x44c0131c6113c030300100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000004000000000000000000000000000000000000000000040001000 [0x1130041e004ce0300200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000000280000000001000002000000000000000000000000000000800 [0x9c0051321402324c702c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000040080000000000000000000000000000000000000000000000800 [0x3480144cc702c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000040000000000000200000000000000000000000000000000040020 [0x3480144c12008990140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000040000000000000000002000000000000000000000000000000020 [0x3480144c850140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000000000000000400800000000000000020000000000000000000000000000000a0 [0xd20051331c02214070140300c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk28
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk28 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x800000000040000040000000000000000000000000000000080000000000000000000 [0x44cea008d213c0200800] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x800000000000100000000000000000000000000000000000000020000000000000000 [0x44ce01040300400] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x800000000000000440080000000000000000000000002000000000000000000001000 [0x113004c718402358d20300300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000000400000000000100000000000000000000000000000000000000000 [0x44cd62900300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000400000000000000000000000000000000000000000000000000080 [0x1133580201c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000400000000000000000000000000000000000000000000000000000 [0x1133580200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x8000000000000000402000000000010000000000000000000000000200000000000a0 [0x113004c9004d2270020d4070140301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000400000000000000000002000000000000080000000000000040000 [0x1133588500c4f0480200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000400000000000000000000000000000000000100000000000000000 [0x44cd61100300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000000400000400010000000000000000000008080000000000000000000 [0xbe00513358ac00c5713c0200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000400000400000020200000000000000000080000000000000000000 [0x1133580228499008be13c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000400000000010000000000000000002000080000000000000000000 [0x113358ac00c6113c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000000440000000000000000000000000000000000000000000000001000 [0x44c01358d20300300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000000400020000010000000002000000000000000000000000000000000 [0xc52b00244cd62140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000000000004000000004000000000000000020000000000000000400000000020 [0xda004b60b80244c710140300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000004000000000000020000000000000000020000000000000040000000 [0x3680144c59008a10780200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000004000000000000000000000000000000000000000020000000100000 [0x44c35008da0500200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000002000000000000000000000000000000000080000000000000000000 [0x44c013640113c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000004000000004000000000000000000000000800000000000040000000 [0x3680144c53008b60780200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000004000000000000020200000000000002000000000000000000000000 [0x44c01368a1008991840200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000004000200000000000000000000000000000000000020000000004000 [0x113004da004c9004350380201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000004000080000000001000000000000000000000000020000000004800 [0xda004c72700244c350080e02c0201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000004000001004000000000000000000000000000000000000000000000 [0x113004da004c02d80200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000100000000000000000000000000000000000000000000000000000000 [0x1133800200400] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000000000000000000000000000000000000000000040000020 [0x44c013a81e0140300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000002000000000000000000000000000000000000000020000000000000000 [0x44ce51040300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000000100000000000000000800000000000000000000000000000000000000 [0x44ce026c0300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000100000000000000000000000000000000000000800800000000100000 [0x1133800211c3b0500300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000100000000000000000000000000000000000000020000000000004000 [0x44ce0008410380200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000000100000000000100000000000000000000000000000000000000000800 [0xe0004b00051302c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000000100000000000004000000000000000000000000020000000000000000 [0x2a80144ce01040300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000000000000000000000000000000000000000000000000020 [0x44cea0140300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000008000004000000000000000000000020000000000000000400000000000 [0x11339c7100cce0b80200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000008000000000000000000000000000000000020800000000000000000020 [0xe714c0244c590140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000000000000000000000000000000000000000000000001020 [0x300144cea0140300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000000002000000000100020000000800000800000000000000 [0x3a80144c7114c032a4800ec0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000000000000000000000000100000000000000000000004000 [0x44c013a8680380300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000000000000000000000000100000000000000000000000000 [0x44cea1a00300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000000000000000000000000000020000000000400040001000 [0x113164023a81e0082e0300200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000000000000200000000000000000000000000000000000000 [0x113004ea2640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000000000000000000000000100000000020000000000000000 [0x3a868009131040200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000400000000000002000000000000000000000000000000000 [0x44cea008be2140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000400000000000000000000000000000000000000000000000 [0x1133a8022f80100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000040000000000000010000000000000000000000000000000000000040000 [0x1133a8ac0480400400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000040000000080000000000000002000000000000000000000000000000000 [0x3a80144cc72140300800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x800000004000000000000400002020000000000000000008000000000000000000000 [0xf22f8022a4a10091315c0200c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x800000000200000000001000000000000000000000000000000000000000000000000 [0x44c013b4013000100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000000040004000000000000000000000000020000000800000000000040000000 [0xda005131c45300cea0780200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000000040000400000000010000000000000000000000080000000000000000020 [0xd60044f005133a8ac0140400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000040000400000000000000000000000000000000000000000000000000020 [0x3580144cea0140300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000040000040000000000000000002000000000000080000000000000040020 [0x3a8d20084f0480244c850140300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000040002000000000100000000000000000000000000000000000000000000 [0x44cea008d92c00200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000040000400000400000000000100000000000000000000800000000000000 [0xea00513358022f88c0ec0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000000040100400000000000000800000000000000000000000000000000000020 [0x380d6009133a89b0140400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000040100000000000000000802000000000100000000000000000000000000 [0x44cea3809b010911a00200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000040004004000000000020000000000000000000000000000000000000000 [0x1133a8ce00cda2840200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000000200000000000004000000000000000000000000000000000000000100000 [0x113004ed2d8020500100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000200000000000000010020000000000004000000000000000000000100000 [0xed005132b0022846e0500300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000002000000000000000002000000000000020000020000000000000000000000 [0xf11c40244ca91640300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000002000000000000000000000000000000000000000000000000000000000000 [0x44c013c40100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000000200100000000000100000000000000000000020000000000000000000000 [0x113380023b4b01640300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000000200000400000000000000000000000000002000000000000000000000000 [0x44c013b4d61840300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000002000000000000000000500000100000000000000000000000000000000000 [0x44c013c4a6008a42300200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000002000000000000000000000000002000000000000000000000000000000000 [0x113004f12140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000004000000000000000000000000000000000000000000000000000000000000 [0x44c013c80100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000002040000000080000000000000000000000002000000000000000000000000 [0x3c40144cea008c71840200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000002000000000020000000000000000000000000000000000000000000001020 [0x113004f10040c004c50140201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000004000000000000000000000000000100000000000000000000000000000000 [0xf2005132000200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x800000040000000000000000000000000100000100000000000800000000040000000 [0x1133d80223074008470780200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000004008004000000004000000000000000000000000800000000000000000000 [0x113004e7368023c8b614c0300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000004000004000000000000020000000000000000000000000000000000000000 [0x44c013c8da2840300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000004000004000000000000000000000000000000008080000000000000000000 [0x44c013c8da0085713c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000004000000400000400002100000000000000000000000000000000000000000 [0xbe005132a4023c8d62900300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000004008000000000000000020000000000000000000000000000400000001000 [0xe700513284023c82e0300300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000004000004000000004000000000000000000000000000000000000040000000 [0x44c01368013c8b60780300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000004200004000000000000000000000000000000008000000000000000100000 [0x44c013c8013b457008da0500201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000004040000000000400002400000000000000000000000000000000000000000 [0xf2005133a8a900cbe2980200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000004040000000000000000020000000000000000000000000000000000000000 [0x44cea008f22840200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000040000000000000000000000000000000000000000000000000000000000080 [0x113004f601c0200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800000200000000040000000000000000000000000000000000000000000000000000 [0x113004f93480200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000040002000000000000100000002000000000000000000000000000040000000 [0x113004e5244023d8b00780300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000040000000000001000000000800000000000000008000000000000040000000 [0xc00051326c5700cf60780200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000040000000000001000000000800000000000000008000000000000000100000 [0xc00051326c5700cf60500200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000200000000000000000100000000000000000000000000000000000000000000 [0x1133e4022c00100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000200000000000000000002000000000000000000000000000000000000000000 [0x44cf92a40300400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000200002000000000000000000000000000000000000000000000000000000000 [0x44cf93940300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000200000002000000400000000000002000000000000000000000000000000000 [0x44c013e4d9008be2140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000200000000400000400010000000000000000000000000000000000000000000 [0x3e4012f80144cd62b00300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000200200000000000000000100000000000000000008000000000000000100000 [0x113004f93b45700ca40500200c00] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk29
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk29 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x800040002040000400000000000000000000000000000000000000000000000000000 [0x3c401408ea009133580200c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x800002002040000004000000000000000100000000000000000000800000000000000 [0x113004f1004fd3a8ce00c8c0ec0201000] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x800000800040000040000000000000000000000000000000080000000000000000000 [0x1133a8023ecd213c0300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800000800000000000000000000000000000000000000000000100000000000000000 [0x113004fb1100200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000202000000000000004100000000000000000000000000800000000000000000 [0x44c013e4f1008b0004b611c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000200200000000001400100000000000000000000000000000000000000000000 [0x1133e4023b4be008c02c00200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000200200000000000400000000200000000000000000080000000000000000000 [0x1133e4023b499008be13c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000204000000400000000002120000000000000000000000000000000000000000 [0x3580144cf92a4033c8a42840300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000202002000000000000000000000100000100000000000800000000000100000 [0x1133e4e500c8c1d0023c4470500300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800000800000000040000400100000000000000000000000000000000000000000000 [0x44c012f8013ecd22c00300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000800000000040000400000000200002000000000000000000000000000040000 [0x113004be004d22648500cfb0480201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000800000000000001000000000000000000000000000000000000000000000000 [0x44c013ec013000100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800000800000002000001000000000000000000000000000000000000000000040000 [0x44c01364c0008fb0480200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000800000000400001000000100000000000000000000000000000000000000000 [0x44c013ec01358c02900300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800002000000000000000000000000800000100000000000000000000000000100000 [0x26c0144c80008fd0500200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000a00000000000001000100000000000000000000000000000000000000000020 [0x1133e4023ecb0008c00140200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800000840000000400000000000000800000000000000008000100000000040000000 [0xfb3580244c9b15c033d8440780300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800000840000000000000000000000000000000000000000000000000000040000000 [0x113004fb004f60780200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800002000000000000000000000000000100100000000000800800000000000100000 [0x2300144c80008fd14c470500400c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800002000000000000000000000000000000000000000000000100000000000000000 [0xfd005131100200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800002000000000400000000000100000000100000000000000000000000000000000 [0xfd00513358a42000400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800002000000000000001000000000000000000000000000000000000000000000000 [0x113004fd3000200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800002000000000000000000000400000100100000000000800000800000000000000 [0x113004fd0048c14c02298800ec0301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800002002002000000000000000000000000000000000000000020000000000000000 [0x44c013f4013c4e51040300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x800008004000000400000000002100000100000000000000000000800000000000000 [0x113004ff3c8d6290042a48c0ec0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800008000000000000000400000000000000000020000000000000000000000000000 [0x44cff008be1c40200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800008000000000000000000010000000000000104000020000000000000000040000 [0x1d0013fc59009132b06e0480400c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800008000000000000000000000000000000000000000020000000800000000000000 [0x44cff008590ec0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800008000000000000000000000000000000000000000000000000000000000000020 [0xff005130140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800008000000000000000004000000000000000000000000000000000000000000800 [0x2d80144cff02c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800008000000000000000000014000000000000000000000000000800000000000000 [0x3fc0144cac008aa0ec0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800008000000000400000000000400000100000000000000000000000000000000000 [0x44cff008a6004d62300200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800008000000000400000000000000000000000000000000000000000000000000000 [0x44cff3580300400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800008000000000000000400000400000000100020000000000000000000000000000 [0x1133fc0229880008be1c40200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800008000040000400000000000100000000000000000000000000000000800000000 [0x44cff3a8a4010d608c0200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800040000000000400000000000100000100000000000000800000000000000000000 [0x44d02008d62908c14c0400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800040000000000004000400000000000100000020000000000000000000000000000 [0x113408ce00c8c004be1c40200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800040000000000000000000000000000100000100000000800000000000000000000 [0x113408022307414c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800040000000000000000000000000000000000000000000000000000000000000000 [0x1134080200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x8000400000000000400000000100000000000000000000000000000000000000400a0 [0x3480144cac04803408070140300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800040000000000040000000000000000000000000000000000000000000000000080 [0x113004d20050201c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800040000040000000000000000000000000100000000020000000000000000000000 [0x3a80140880009131640200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800040000040000000000000000000000000000000000000000000000000000001000 [0x44d023a8030300100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800040000000000400080000000000000000000000000000000000000000000040000 [0x4080131c0144cd60480300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800040002000000000000000000000000000000000000000000000000000000000000 [0x113408023c40100800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000000000000000000000000000000000000000000000100000 [0x44d07008da0500200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000000000000800000100000000000000000000000040100000 [0x9b005132000241c1e0500300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800048000000000000000000000000000100000000000020800000000000000000000 [0x102005133fc5900c8c14c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800040040002000000000000000000000100000100000000800000000000000000000 [0x102004f600513394022307414c0301000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800040004000000000000000000000000000000000000000800000000000800000000 [0x44c01408f20085308c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 6 0x8000400020400004400a00000100000000020000000020000800000000000000410a0 [0x3480231cc51844f010d62b012030044088501c05010053c4d2008c51844f00c0c01c0200c0044c01, 0xf1004ea] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800042002000000000000000000000000100100000000000800000000000000000000 [0x3f4f1009134088000c8c14c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800040040002004000000004000000000000000000000000800000000000000100000 [0x4080144ce5008f6368b600c530500201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000000000000000000000100000000000800000000040000000 [0x1131d00241c470780300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000000000000000000000000000000000000000000040000080 [0x113005070780201c0100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000000000000000000000000000000000000000000000000000 [0x11341c0200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000000000000000400100000000000000000000400000000000 [0x44d070088e004800b80200c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800800000000000000200000000000000000000000000000000000000000000000000 [0x11341c023240100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000400000400000000000000000000000000000000000000000 [0x44d07008be2980200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000400000000000000000020000000000000000400000000800 [0x11341c020b8012f87102c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000400000000000000000000000008000000000000000000000 [0x2f80144d0715c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000000000001000000000000000100000000000000000000000000000000 [0x44d07008c02000200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800000000000000000400002000200000000000000000000000000000000000000 [0x2f80144ca9009072640200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800800000000000400000000000100000000000000000008000000000000000100000 [0x44d0715c03358a40500300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000000040080000000000000002000000000000000000000000000000000 [0x41c013480144cc72140300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800000000000040000000000000000000000000000000000000000000000000880 [0x44d07008d202c0201c0100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000000000000000000000000000000000000000000000000820 [0x3680102c0144d070140300c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x800800200000004000000000000000000000000000000000000000000000000100000 [0x11341cf900cda0500200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000000000400000000000000000000000000000000000000000 [0x44d07008da2980200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000000000000000000100020000000000000000000000000800 [0x107004da2000244c7102c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000000000000000000000000000000000020000000040000000 [0x44c0136841009070780200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000000000000000000000000000000000000020000000000080 [0x44d07008da0043501c0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000000000001000000000000000000000000000000000100800 [0x11341c023689c0081402c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000000000000002000100000000000800000000000040100000 [0x36801244800091314c0241c1e0500301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000400000000000000000000002000080000000000000000000 [0x113004da2f80241c6113c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000000012000000000000000000000000000000000000100000 [0xda005132a40241cac0500300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800800000000004000000000002020000000000004000000000000000000000000000 [0x41c01368012a40144ca11b80301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800800040000000000000000000000000000100000000000000000000000040000000 [0x1132000241cf60780300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x800840040000000000000000100000000000100000000000000800000000040000000 [0x41c013d8b00091320002408470780301000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800800800000000000000000000000800000000000000000000100000000040000000 [0x44c9b009073ec440780400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x800800800000000000000000000000000000000000000008000000000000000000080 [0x11341c023ec5701c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 6 0x800800204200004400000400012120200000000004002008080000000000000100000 [0xf2368d62f80444cac2a4033b4991840341cf915c4f010a42846e0500401400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x800840000000000000000000100000000100000000000000000000000000000000000 [0x41c0144d02008b02300200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x800802040000000000000000000000000000100000000000000000000000040100000 [0x3f40144c80009073d81e0500400c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x801000000000000000000000000000000000000000000000000000000000000104800 [0x44c01420010500e02c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x801000000000000000000000000000000000000000000000000000000000000100000 [0x44c01420010500100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x801000000000000000000000000000000000000000000000000000000000000004020 [0x44c014200e0140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x801000000000000000000000000000000000000000000008000000000000000000000 [0x1080051315c0200800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk30
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk30 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x820000800040000000000400000000000000000000000000080000000000000000020 [0x44cea0090d13c023ecbe0140300c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x808000240000000000000000100000000000000000000000000000000000040000000 [0x44d0b3e4033d8b00780300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x801800000000000000000000000000000000000000000000000000000000000100080 [0x11300508005070500201c0101000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x801000800000000000001000000000000000000000000000000000000000000000000 [0x44c01420013ec013000101000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x801000000000000400000000000000002000000000100000000000000000800000000 [0x44cd6009082446808c0400800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x801000000000000040200000000000000000000000000000000000000000000000000 [0x44c01420d23240300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x801000000000000000000004104000000000000000000020000800000000000004000 [0x44c01420b62c0032a847008590380201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x801000040000000400000000000000000000000000000000000000000000040000000 [0x44c01420d6008f60780200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x801000000000000400000000000100800000000000000000000000000000000000000 [0x1083580244ca426c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x801008000000100000000000000000000000000000000000000000000000000004000 [0x1133fce000d080380200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x801008000000000400000000000100800000000000000000000000000000000000000 [0x420d6009133fca426c0400800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x801008000000000000000000004020000000000100000000000000800000000000000 [0x420ff00913284022a8740ec0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 6 0x801008000040100400000000000100802000000000100000000020000000800004020 [0xea26c0244cff380d629041019082446808c0e0140600c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x801008000000100000000000000000000000000000000000000020000000000004000 [0x44cff38003420410380300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x808000000000004000000000000000000000000000002000000000000000000000800 [0x3680142c610091302c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x808000000000000000000000000000000100000000000000000000000000000000000 [0x11342c022300100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x808000000000000000000000000000000000000020000000080000000000000000000 [0x44c710090b13c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 6 0x801802840000000400001000000100800000100000000008000100000000040100080 [0x10053ec01300a4008f60781400cfd26c5701c04010fb0041e050023f4c001c0300c0044c0142001, 0xfb004c000513358a420044015073d81e050043f49b15c07] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x808000000000000000001400000000000000000000000000000000000000000000000 [0x1130050b300022f80100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x808000000000000000000000000000000100000000000000800000000000000000000 [0x44d0b0088c14c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x808000040000000000000000000000000000000000000000800820000000040000000 [0x42cf60091314c4100c470780200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x808000000000004000000004000000000000100000000000080000000000000000000 [0x113004da2d88000d0b13c0200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x808000000000004000000004000000000000100000000000000020000000040000000 [0x44d0b008da2004100cb60780200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x808000200000000000000000000000000100000100000000000000000000000000000 [0x11342cf900c8c1d00200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x820000000000002000000000000000000000000000000000000000000000000000000 [0x44c01434013640100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 6 0x808808000000004000001404000400000400100020002000080000000400000000820 [0x300b6200610b8052384f02c032f8710140301507004da2d8a600c8e02c022f871014030100042c01, 0x11341cff00cda29802] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x808008000000000000000000000400000400000000002000000000000400000000800 [0x44cff008a60050b1842e00c8e02c0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x808008000000000000000000000000000000000000000000000000000400000000000 [0x44c0142cff0b80300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x808002002000004000000000000000000100000100000000000000000000000000000 [0x1130050b3f4023c4da0088c1d00201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x808800000000004000000004000000000000100000000000000000000000000000000 [0x10b0051341c02368b62000300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x808008000000000000000400000000000400000000000000000000000400000000000 [0x11342cff00cbe0048e0b80200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x820000000000000000000000000000000000000000000000080000000000000000000 [0x1130050d13c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 7 0x80980a000240102400020000000100a020020000201020088000200200008000040a0 [0x3a89b1a00701405010003b4d6004d93140241cea26c031c441009082446808c0e014060140042c02, 0x15132907115c043f4d614c4108c0e018851a03501c050140644ca400908244023f4c514c2303805, 0xd9314023fcea3809b0110841c9924461] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 6 0x808842242002004000000004100000002100100100000000800820000000040100000 [0x394910088c1d04100cb611c1e00c040010b3f4013c4e50090b408b000cda2d880104040100041c03, 0x200032307414c41010f111c1e05004015133e4e500c8c004da200023d8b62c01e01004000fd36801, 0x1133e4e500cf6368b62c00440891] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x820000000000000000000000000000000000000004000000000020000000000000000 [0x4346e009131040200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x820000000200000000000000000000000000000100000000000800000000000100000 [0x10d3b40244c74008470500200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x820000000000100000000000010000000000000100000000000800800000000000000 [0x10d004e02b00244c74008470ec0201000] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x820000000000100000000000010000000000000000000000000000800000000140800 [0x434013800144c12008ac0ec1402c0401000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x820000000000100000000000000020000000000004000020000020000000000000000 [0x1b801434a11640344ce01040300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x820000000040000000000000000000000000000000000000000000000000000040000 [0x4340144cea0480300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x820000000000100000000004000000000000000000000000000020000000000004000 [0x10d00513380022d8410380300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x820000200200000000001000000000000000000000000000000000000000000000000 [0x44c01434f93b4033000100c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x820000000200000040000000000000000000000000000000000000000000000000000 [0x1130050d3b4023480100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x820000000200000000000000100000000000000000000000000000000000000040000 [0x44c01434013b4b00480300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x820000800000000000000000000000000002000000000000000000000000000000000 [0x1130050d004fb2140200c00] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000004000000000020000000000000000000000000000000040001020 [0x120004ce030022841e0140300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000080000000000000000100 [0x4f005200200200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 7 0x821808000200104440200004114120202400100104002020000920800400840144800 [0x2d8800ec2e010da3584108c120146e0380b00c05348012d88e0b803104120380300c004340141c07, 0x4ed23801324b62c0ac18405348aa2003b010a11b84408c1203806010003fcd2324b000ca423802, 0x20002348aa1d03b011081102300cac1b8140380b0140542091008d23243b00c230500e00c0300113, 0x1845900c740b81e00d081b84402c0401508348c9244610148e0b81e00c0200113004da324a400891, 0x380401000325131d002434a428459010470781400c3b0b81200c0400108348c92b0032a88e00891, 0x2004700c992447408c04238440b81e01004000ac44c74008e02384700cd6200441042e014a116414, 0xd0d2c09118459014b6238470ec2e078063584410423048052846e0500e02c050190d290a100caa, 0x113380aa29080014d226474] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 7 0x820802204208004400021404016121200402100104402028080020020000800100800 [0x2906e02c040140041cf939c022d801434ed368a1011073c8ac2700444caa290800d405014003f40b, 0x1d0022648018435010c50500b00c03000f200cf9368d62f803300b6008a92000223885104230110d, 0x10052f80116401264740d403314ac0500b01004000c0314b6008aa1d0022849902c0300c00358aa, 0x2b0032386a008740d40200c004340139cc52d8ac00cbe1d0022a85900899200610d404290a10500b, 0x13c0b01404000d63c801314b62b0033b4a92846a010991d06e0d423014a42385713c0b014053c8b6, 0x10992145700c4f1043508c043148e0500b01005000f22d8012a8a928403264741b86a010c523857, 0x2a4610d4041b84f02c03014c0004a9005132a8741b83501403000c5004da44caa1d003434a920061, 0x500400c002f8be004aa004850d402270741a814010040010d008b63008e00874005132a85900cac, 0x2a8a90089c2647400c851640213c35008a42846e1a81402c06014aa2a46a00c991b83500ca428459, 0x264741a8032384f08c03014002b10d004ed2f80227099008c01844f00cc52386a08c140140500113, 0x4be004992147400cc52385713c042906e0500b01005000a9434a1008ed2f88500cc02a8a420004, 0x2a88e00cbe2707400d0d3149920061014ed2145915c0413c410d423010a42846e1a81402c06018c0, 0xc0] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x820008000200000000000000000000000000000000000000000000000000000000800 [0x44c013b401434ff02c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 6 0x820000a00240002040001400100000200002000000000000080000000000000040020 [0x480201000434d9004ed2f8023ecd226403300b013c03010d2004d9300022f80100c004340144c02, 0xf93a8d200cd9300023b4be008b013c1200cfb2648501404014d2004d9300022f885008ea] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 6 0x821008000200100000000004114020000000000104000020000820800000000144800 [0x2c0aa0ec12010a11b8140380b01405420b6009132a87400ce011c1400cac10412038040100043401, 0x420e02d8ac010ed1644700d133fc7410404] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 7 0x821000a04240002044201404106000a021021000001020080801200204000000411a0 [0x13c042648c1842e010d90300801c040150834802300013c8be0b8033640801c03010004340144c07, 0x14aa004b0230022648018435010440480800c04000f2004f9420d2324033ecf23b4be010c02c091, 0xc440480800c030010d008f22a801300b62c08c011082f84400c99200610d40426c680480c02005, 0x13c410480411008014030148c00499214021844f104031100801403010002a8ea348aa00c8510435, 0x1c03010d92a83500c1202002008002f801434032d8ea2a48c00cd23248515c042648018435010b0, 0x13c021101202003010002a4990049b13c1200cbe1100500c03000d92a80121435008440480236408, 0x1100501805000d926491214032f8440084f0d4022a8120300326c0801c05010052f8012648500891, 0x1043500c440480800c040010d008c0338014348c008ea348c926c9915c0613c41048033ecbe20068, 0x3b485104350109b0480c02004014a9004d215c02264350089b0480800c04000be34801420be00885, 0x2648500cfb2f84f00c61110410b80426c680200701405014002a9082a4023ecd2264033385711003, 0x1508338be20044014b01844f10435014fb3b4570b812030063a89b1a00801c05018064348c008ed, 0x10d2a48c00cd23249924485] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000000000000000000004800 [0x4800e02c0300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000000000000000000000100 [0x1200200200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 7 0x828848800208100004280400106101000502100120002008080800800400000001080 [0x238570300401400408c9004ed23802434b01844f0108c11c3b0b8043ecbe2700c01c050140044c07, 0x23061014a9270800ec043ec8515c0701005000ff41cfb008e731c02434a9230032f89c1d071010ed, 0xc050010739cc9008aa2908000c8c1d03b00cc72704f01c04010003b4be004ce2a88e00ce7324b0, 0x1d07100d0b324c72a46101404000fb4340142cc931cb0010a42388500cce2f8800ec2e014a903007, 0x3389c15c0c01c05018a9004740050d42ca415c4f014e0238470b8040100039ce0004ce2908e00caa, 0x380aa23803434c92908c010be214741c40442cc72c06113c052a48011c3b0b805] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000000000000400000001000 [0x1200042e0300200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x10000000000000000000000000000000000000000000000000000000000000000001000a0 [0x48014008070140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000020000000000000000020000000000000000000020 [0x48001284590140300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000001000000000000000000000000000000000100000 [0x4809c0500300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000020000000000000000000000000020 [0x120004710140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000000000000000000000000800000000000000000000 [0x4800114c0100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000020000000000000000020000000000000000000000 [0x120004a11640200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000001000002000000000000000000020000000100020 [0x4809c05003214350140300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000080000000000000000000000000000000000020000000100800 [0x1200d40231c1402c0300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000004000020000000000000000000000000000000000000000 [0x480012d8012840100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000002000000000100000000000000000000000000040000 [0x480a9200030480100800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000004000000000000000100000020000020800000000000800000000 [0x120338021c401230590085308c0201000] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x1000000000000000004000000000000000000000000000000020000000000400000001000 [0x36801480590082e0300200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000400000000000500000000000000000000000000000000000000000 [0x480a6008d62900200800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000040000000000001000000000000000000000000000000000000000 [0x480d22700300400] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000040000000000000000000000000000000000000000000000004800 [0x1203480e02c0400400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000004000400000000000000100000000000000000000000000000000 [0x48001338be2000300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000400000000000000000000000000000020000000800000000000000 [0x35801480590ec0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000040200000000000000000000000000000000000000000000100820 [0xd2324024801402c030140100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x10000000000000000040000000000000000000000000000000000000000200000000000a0 [0x120368020d4070140300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000004000000000000000000000000000000000000000000000000000000 [0x1203680200400] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000400000000002000000100000020000000000000000000000000000 [0x480013588c008a91c40200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000004000000000000000000000000000000020000000000000000000000 [0xda005201640200800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000000004000280000000000000000000000000000000000020000000004000 [0xda004c931c02480350380300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000000004000080000000000000000000000000000000000000000000000000 [0x1203680231c0100800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000004000000004000000000000000020000020000000000000000000020 [0x120368022d871008590140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000004000000000000000000002000000000000000000000000000000000 [0x120004da2140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000000004000200000000001000000000000000000000000000000000004000 [0x3240127001480da0380300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000000004000080000000000000000000000000020000100000000000000000 [0x1203680231c591100300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000002000000080000000000000000000000000000000000000000000000000 [0x120004e531c0200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000002000000000000000000000000000000000000080000000000000040100 [0x4800113c01394120200300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000002000000000000000000000000000000000000000000000000000000100 [0x120004e50200200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000002000000080000000000000000000000000020000000000000000000000 [0x48001394c71640300800] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145Chunks.Chunk31
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source145Chunk31 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x1000000800000000000040080000000000000000000000000000000000000000000004000 [0x41c0131c01480d20380300c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x1000000000200000000000000000002000000000100000000000000000000000000000000 [0x3e401480a92000300800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x1000000000000048000000000000000000000000000000000000800000000400000000000 [0x1203a8e700c530b80200800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000008004000000000000000000000000020000000800000000400000000000 [0x1203680239c71008530b80200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000008000000000004000000000000000020000000000000000000000000000 [0x480e7008b61c40200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000008000000000004000000000000000000000000000000000000000000000 [0x12039c022d80100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000008000000000000000000000000000020000020000000000000040000000 [0x1c401480e7164030780100c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000008000004000000000000000000000020000020800000000000000000000 [0x480ce1640339c7114c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000008000004000000000000000000000000000000000000000400000001000 [0x12039c023382e0300300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000040000004000000000020000000000000000000000000000000000000020 [0x1203a8ce00ca10140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000040000000000000000000000000000000000020800000000000800000000 [0x120164023a85308c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000040000000000000000000000000000000000020800000000000000000000 [0x48059008ea14c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000000040004004000004000000000000000020000000000000000000000000020 [0x480da008ea338b600c710140200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000040000004000000000400000000000000000000000000000000000000000 [0x3a801480ce2980300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000004040000000000000000000000000000000000000800000000000000001000 [0x480013a853008f20300200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000002040000404000000000000000000000020000000000000000000000000000 [0xd6005203a8ce00cf11c40200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000002000000004000000000100000000000000000000000000800000800000000 [0xa4004ce0ec02480f108c0300c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000000048004000000000000020000000000000000000800000000400000000000 [0x480ea39c03368a1008530b80200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000004040000000000000000000000000000000000000000000000000800000000 [0x3c801480ea08c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000004000004000000000000000000000000000000000000000000000040000000 [0x480da008f20780200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000200000000000000000000000000000000000000020000000000000000000000 [0xf9005201640200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000004048000000000000000000000000000000000000000000000000000000000 [0x3c801480ea39c0300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000004040000000000000000000000100000000000000800000800000000000000 [0x480013c8013a8530088c0ec0201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000200000000000000000000000000000100000000000000000000000000000000 [0xf9005202000200800] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 5 0x100000000a000000000000000000000100000000000020000020000000800000000000000 [0x3f4013fca41c403480590ec0300c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x1000000002002000000400000000000400000000000000000000000000000000000000000 [0xfd35802480f12980300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000002000000000000000000002400000000100020000000000000000000800000000 [0x200013f4a91c403480a608c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000000200002000000000000000000000000000000000000000000000000000000000 [0x120004f93940200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000000200000000000000000002000000000100000000000000100000000000000000 [0xf92a402480801100300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000002002000000000000400000000000000000000000020000000000000000000000 [0x480013c4be008fd1640200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000002000000000400000000002400000000100000000000800000800000000000000 [0xa9004fd3585300d20298800ec0400c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000008000000000400000000002000000100100000000000000000000000000000000 [0xff004d623002480a92000300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000008000000000000000400000000000100100020000000800000000000800000000 [0x8c00520200022f8710085308c020108c004be2000208c0100c003fc01] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000002004000000000000400000400000100000000000000000000000000000000000 [0x3f4013c801480a6008be2300201000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000008000040000000000000000100000100000000000000800000000000000000000 [0x480ff008ea2908c14c0400800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000000040000000000000000000002000000000100000000020000000800000000000000 [0x40880009202a4590ec0400800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000000040000000000000000000000000000000000000000020000100000000000000000 [0x40801480591100300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000040000000000000000000000000000000000000000000080000000000000040000 [0x480014084f0480300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x100000000a002000000000000000000000000000100000000000800000000000000000000 [0xf100520200023fcfd14c0300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000040000000000000000000002000000000100000000020000000000000000000000 [0x10220002480a91640300800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000040000000000000000000000400000000000020000020000000800000000000000 [0x1020047100520298590ec0400c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000000800000000000000000000000000000000000000000000000000000000000100820 [0x1200500b00d070140200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000000800000000000000000000000000000000000000000000000000000000000000080 [0x1070052001c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000000040000040000000000000000100000000000000000000800000800000000000000 [0x120004ea2905300d020ec0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000000800000000000000200000000000000000000000000000000000000000000100000 [0x32401481070500300800] (by decide +kernel))
              (.empty)
              (.empty))))))
    (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000004000000000000000000000020000000000000000000000000000 [0x480ce009131c40200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x1000020000000000000000000000000000000000000000000020000100000000000000100 [0x10d16402480440200300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x1000001000000000000040000000000000000000000000000000000000000000000000000 [0x481083480300400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x10000010000000000000000000000000000000020000000000000000000000000000040a0 [0x4810803803214070140300800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000001000000000000000000000000000000002000000000000000000000000000000000 [0x120005082140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000001000000000000000000000000000000000000000000000000000000000000000000 [0x1204200200400] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000001000000000000000200000000001000002000000000000000000000000000004800 [0x2700132485009204200e02c0400c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000001000000000000000080000000000000000000000000000000000000000000000080 [0x48108008c701c0200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000020000000000000000000000000000000000000000000000000100000000000000000 [0x10d005201100200800] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 7 0x100000800a046208106444280004104000000500000004402008880020800400000141800 [0x39caa0ec0c01004000fd3640139cd22c08c18405338b623857010c92a86e1a83b04806010003fc08, 0x14c04324b02306a04805338aa238570300b01805000f1480f63b4da010f2364c700cc92d8b023004, 0x13c3b02c0401461004e7324b023012014d215c4f02c0400c003c801380ed3640239cd6008c72d861, 0x14c0331c6113c41010570b8120300401400480d233802364b01a80339c8c18453010c915c1200c6e, 0x2c0501400368d22a80239cc923053010c713c021b83b0500b01004000ed42cf2008aa1a8022d88c, 0x2d88c1040335814008f613c3b0480401400364d2004c931c021b84f0090b184530b804338aa2380c, 0x3d8d215c4f010e731c5305004358b0230410b812018aa2386a0ec0c02c060190b004d2338c915c04, 0x10b3c8ce1b804324b618403] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000001000000000004040080000000001000002000000000000000000000000000000020 [0x36801480d2008c727002420850140301000] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000020000000000000000000000000000000000000000000020000100000000000000000 [0x43401480591100300800] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000000000000000000000000000000000000800000000400000000000 [0x12000513004530b80200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 6 0x1000020040200002004000080000002000000000100000000020080100000000000040100 [0x408da20003434a916403394c713c0311012020030150d005023e40231c013944f048030100048001, 0x3e401] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000020000000000004000000000000000000000100000000000080000000000000000000 [0x1203688000d0d13c0200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000020000000000000000080000002000000000000000000000000000000000000000000 [0x1200050d004c72a40200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000000000000000000000000000000000000000000000000000000000 [0x4800144c0100800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 7 0x1000029040a0624a1064002a1004012120000400100000142028080900000000000045980 [0x3eced16447010da290a104804394c515c07010053c44700812004ea394c001c0400c004340142012, 0x4803010003c520004ea39ce500ce02384700c440480800c04000f20090d42cf93c4033a8c019803, 0xd023a8ac00ce02d88e11c041101203803394d931c0801c0501502004d931c02300b6238033a8e7, 0x14f13940231ca9008d93148e00cc01980e00c04394c7008c5198020080048001408013ed2039cc0, 0x300300c004800142d203c4e03680442cc931ca9010c02908e00cc52b06618404394d92840e02c05, 0x3c8e7394023a8da2d8033585911c033146811012038053648e0300b0100539401314b611c031a012, 0x1844700cc52385713c0b014440480800c05324014808e008e02a48011c0419861110030100039401, 0x14d6004c02d80239cd931c59010ed238570300401000408013c4f93a8e732404480e02a48001066, 0x1a0120300401000480023e4ed35802300b620003364c718459010ea39cc9048042908e15c0c02c05, 0x2c041a0120300801005314b6008a102c0231c680200300c00358ac004a1004c7314b618447014a4, 0x2a447010a42385713c0b014681100e020040140039cb62b002300a1008c73146116447014a420044, 0x36802324ac2a4034086811c032006111003380a4238660300501400394c52d8ac00d02284023b4e0, 0x1980e01003000c7004ed408a1008b61a0022b066008c73146113c47014a415c12030040140048120, 0xe0324ac0090220002300a41a04f010c51100e02c043a866020070100540801300a4200033a8ac, 0x1644400c660300700c03000c9004da324c0008d91845900c68048021100e02c033145713c0701005, 0x1c0401400358c71a0022b0a9164033006113c033148e1100b010660300801c040148e1a04f00cc5, 0x8c5164440380423857030030140040902004ea324b600cd92a4a100cc52385713c0b014c71a008, 0xc05000c9284012000113c47008c73146116444014d90300b00c05000ea2d801364c72a40330066, 0x11c03290801100331c680200701004000ac36401200013148e1a04f11c05284591100e0106603007, 0x2d8801a00431ca91845911c052905713c12010a11100e02c041980c0200701006364c0284032384f, 0xd93148e00cc0] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000000000000000020000000000000000000000000000000040000000 [0x12000513004a10780200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000000000000000001000002000000000000000000000000000000000 [0x4809c009132140200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000000000000000000000002000000000000000000000000000000000 [0x120005132140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000000000400000000000000000000000020000000000000000000000 [0x120004be005131640200c00] (by decide +kernel))
              (.empty)
              (.empty)))))
      (.node (GraphRow.ofTrace masks145 6 0x1000800000004048004004000004000020000000000020000020800000000400040001020 [0xea36802480e71640344cb61c453010f23382e030042841e0140301400] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x1000800000000008000000000000000000000000000020000000000000000000000000000 [0x4800144ce71c40300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000400000400000000000000000000000000000000800000800000000 [0x113004be0ec02480d608c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000040000000000000000000000000000000000000020000000000000 [0x480d2009130d40200800] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000800000000000000004000000000000000000000020000000000000000000000001000 [0x4800144c71008ce0300200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000800000000008000000000000000000000000000000000020000000000000040000000 [0x4800144ce7164030780100c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000800000000000004000000000000000000000000000000000000000000000000000020 [0x480da009130140200800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 5 0x1000800000004008000000000000000000000000000000000000000000000400000000000 [0x4800144ce7008f20b80200c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000800000000040000000000000000000000000000020000000800000000000040000000 [0x120005131c45300cea0780200c00] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000800000000040000000000000000000000000000020000000800000000000000000000 [0x1203a80244c7114c0300800] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 5 0x1000800000004040000004000000000000000000000020000020800000000000000000000 [0x1203a8023c8ce1640344c7114c0300c00] (by decide +kernel))
              (.empty)
              (.empty))))
        (.node (GraphRow.ofTrace masks145 5 0x1000801000000000000000000000000000000002000000000000000000020000000000000 [0x1204200244c850d40300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x1000800008000000000000000400000000000100000000000000800000000000000000000 [0x120005133fc022f88c14c0300c00] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 5 0x1000800002006000000000000000000000000000000000000000000000000000000000000 [0x12000513004fd004f23c40201000] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 7 0x1000800000004248106404200004016020200102100120440020800100000400040105120 [0xcaa1c45300c991d02e07804010002b0a100474004aa1a80c00c992146601404010002d80248009, 0x140501400338a10048c1980244caa1c453010f21a82e03004264851d01e0140501485004a12306a, 0x1c41400d13198440140400c003c802324e0368d600ca923002364851c4031a86605003284990780e, 0x3b4e03582e03005284591100e01405014e03588000c740500244c661100501003000d93808000874, 0x200500803000d62a4a1008991d06a00c440200500c03000e7008b636880009131d07100c6605002, 0x4ac364aa2a40321474008a11641400c991a80c00c661100801404014d92a8a928404264741a803, 0x21403368992006a010aa1d07114c041102e078080100539caa2000323074008531100800c03000ed, 0x1d07105003198440200501005230012648500814004661100801404010002a8013c8a12300239cd9, 0x1640144caa1d07114c052a42e030031101e0200501005000da3a8a92300344ce7214033809920003, 0x14c020b80c0200301400284ea00513200022648c1d003380d619814010440780500c05000d919801, 0x35885164051d07114c14010ed2646a0b80c014440780e02005014063a8012000139cd62146601074, 0xe02a8a9200043a88c1980344ce7] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 6 0x100080004a006040000404000400002500000100100020000020800000800000800000000 [0x40880009133385900cd62908c14c04010003c4fd005023c8022f88c009132907114c040100048005, 0xea44c013c8012908c008a62003b00c04000fd2f871008a92305900cd614c2300c03001023a801, 0x338be2000344cff29071010a9230590ec042985308c03014f2004d6200022f871008a61643b00c04, 0xf235802] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000800008000000000400000400000000000000000020000000000000800000000000000 [0x480d6009133fc7100cbe0ec0200c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty)))
          (.node (GraphRow.ofTrace masks145 7 0x10008088422420420040002a1004100020002102100124002020880920000000040104020 [0x42d023e44f010851d00500c04000b642c013f4851d0032306114c03408470780301000394024800b, 0x4080241ca12300244d0b408f9214053f4741c453010c71844f104043144707805010053f40128401, 0x2d84103804014e5004c931cb000cda2d88000c03000fd3c40131c013006e008e52d8410380401000, 0x1644700c911d07110404314440780e014050140042cf13940231cb0008c02000242cc92146e010da, 0x1100331cc51644705005014f631cb62c0042848c008801100200c003f4013e4e5004ea368b600c8c, 0xc04000ea300b6008c7164022307414c0300c00408023c4b6004c02848c00cf62c0741c40420061, 0x14003a91331c0230080008b01d002324b62306114c052445901403014c700480004740049118459, 0x10a1164440380501405000c928401244851d071010f61b84f00c80184441040431cc51644705005, 0x8911c4023f46e0081e0380500c04000c70048c36880009133d8741c4043944f104033f4c511c14, 0x110410380401000409134088000cfd2147100ce52444f00cf61b81400cc51101e038050140540880, 0x1d07114c043f4c02446113c05314440780501005000da300b61c4033d8741b803394c73145901053, 0x18e5004c72c085164041d07114c033f46e13c033d8a10781403805014002006e004e531c5900d13, 0x394c02d871011133d8741b8043f485164032c0911844f1040531cc514c4705005284440780e01405] (by decide +kernel))
            (.node (GraphRow.ofTrace masks145 6 0x10008018000000000040402800000000010000020000000000000000000200000001048a0 [0x14da004c9004d20380b00cc72140700c0400107420d23240336814038034809c01c0300c0044c02, 0xda00508348c900cc727002480140380b010850d40701404] (by decide +kernel))
              (.node (GraphRow.ofTrace masks145 5 0x1000801000000000000000200000000000000002000000000000000000000000000004000 [0x113004c921402481080380300c00] (by decide +kernel))
                (.empty)
                (.empty))
              (.empty))
            (.node (GraphRow.ofTrace masks145 7 0x10008218000000480040402a00000145218020020000200400000800000200008001048a0 [0x38024809c01c0300c0044c014350d368a400cc931c2300cd20380b00ca62146601c040100041c06, 0x143501c0500c05000da48108008ea348aa00ce731c9c00cac0500e00c850d40700c05420d200814, 0x2847100cc73144f00d1329085198050140400120324c7009132a87100cc52b06600d083489113c0b, 0x50032983501c0501004000d231cc5009082448500ca613c3500ca11c41402c04010003a8ac004aa, 0x10c52b09c198044209113c23010a10500e02c04298850d40701405018c73140244ca41980328423, 0xe7324c726c0444caa29071] (by decide +kernel))
              (.empty)
              (.empty))))))

end Lean214.Graph144


-- Source module: Graph144Source145
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private def sourceTable145 : GraphTable masks145 :=
  .node (GraphRow.ofTrace masks145 5 0x2000000000000001004010000000000000020000000000000000000000000000 [0x3f4012b001300b61c40300c00] (by decide +kernel))
    (.node (GraphRow.ofTrace masks145 5 0x2000000000000100000000000000000000000000000000000000100000 [0xb0004e50500200800] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x1000100000000000000100000020000000000000000000000 [0xc000474004b01640200c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x100000000100000000000000100000000000000080 [0x290801100301c0100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x100000000000000000000000000000820 [0xb004800140200800] (by decide +kernel))
            (source145Chunk00)
            (source145Chunk01))
          (.node (GraphRow.ofTrace masks145 5 0x4000000000000100000002000000000000000000000000 [0x2d8801840300400] (by decide +kernel))
            (source145Chunk02)
            (source145Chunk03)))
        (.node (GraphRow.ofTrace masks145 5 0x2000000000000000000000000000400000000000000000000000000 [0xd91a80200400] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x4000000010000000000000000000000000000000000000004000 [0xce004ac0380200800] (by decide +kernel))
            (source145Chunk04)
            (source145Chunk05))
          (.node (GraphRow.ofTrace masks145 5 0x4004000004000000000000000000000000000000000000000000000 [0xda004ce2d80200800] (by decide +kernel))
            (source145Chunk06)
            (source145Chunk07))))
      (.node (GraphRow.ofTrace masks145 5 0x4200000000000000000000000000000000000008080000000000000100000 [0x3c8ed0085713c020500100c00] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x240000000000000000000200002000000000000000000000000000000000 [0x3a8013b4992140300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40000000021000000000000000000000000000000000000000000100900 [0xc0004c50500b00cea0200200c00] (by decide +kernel))
            (source145Chunk08)
            (source145Chunk09))
          (.node (GraphRow.ofTrace masks145 5 0x2040000000000000000000000002000000000000000000000000000040000 [0x3c485008ea0480200800] (by decide +kernel))
            (source145Chunk10)
            (source145Chunk11)))
        (.node (GraphRow.ofTrace masks145 5 0x200000100000000000000120000000000100000000000000800000000000080 [0x380a4284031d03b008f901c0200c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x40200000000000000000000000000000000000000000000000000000004020 [0x3d8ed0080e0140200800] (by decide +kernel))
            (source145Chunk12)
            (source145Chunk13))
          (.node (GraphRow.ofTrace masks145 5 0x800000100000001000000000000000000000000020000000000000000000000 [0xe0004c0004fb1640200c00] (by decide +kernel))
            (source145Chunk14)
            (source145Chunk15)))))
    (.node (GraphRow.ofTrace masks145 5 0x8000200000000000000004000000000000100000000000800800000000040000000 [0x2000142cf914c032d8470780300c00] (by decide +kernel))
      (.node (GraphRow.ofTrace masks145 5 0x48000000000000000000002100000000000000000000000000000000000000000 [0x2a401408ff2900300800] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x8800000000000000000010000800000000000000000000000000000000000080 [0xff004fb004ac0049b01c0201000] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000020000800000000000000000 [0x3fc5911c0300400] (by decide +kernel))
            (source145Chunk16)
            (source145Chunk17))
          (.node (GraphRow.ofTrace masks145 5 0x40000000104000200000000020000000000120000000000000000000000000000 [0x32401408e0368a1010741c40200c00] (by decide +kernel))
            (source145Chunk18)
            (source145Chunk19)))
        (.node (GraphRow.ofTrace masks145 5 0x1000000000000000000000000000000002000000000000000000000000000100000 [0x108214020500100800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000040000000000000000400000000000000002000000000000000040040000 [0x107184022981e008ea0480200c00] (by decide +kernel))
            (source145Chunk20)
            (source145Chunk21))
          (.node (GraphRow.ofTrace masks145 5 0x8000000000000000000000000000000000000000000000000000000400000000000 [0x10b0b80200400] (by decide +kernel))
            (source145Chunk22)
            (source145Chunk23))))
      (.node (GraphRow.ofTrace masks145 5 0x8000000000000000400a0000000000000002000000000000000000000000000041000 [0xd2004c50051331c8500c120300201000] (by decide +kernel))
        (.node (GraphRow.ofTrace masks145 5 0x20000040000000040000000000000200000000000000000000000000000000004000 [0x10d3d802348990380300800] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x20000000000000000001000000000000000000000000000000000000000000000080 [0x10d004c001c0200800] (by decide +kernel))
            (source145Chunk24)
            (source145Chunk25))
          (.node (GraphRow.ofTrace masks145 5 0x21000000000000000000004100020000000000000000000000000000000000000800 [0x420b62c003434a102c0300800] (by decide +kernel))
            (source145Chunk26)
            (source145Chunk27)))
        (.node (GraphRow.ofTrace masks145 5 0x801000000000000000000000100020000000000000000000000000800000000040000 [0x113005082c0022843b0480300c00] (by decide +kernel))
          (.node (GraphRow.ofTrace masks145 5 0x800000200200000000000400000000000000000000000008000000000000000000000 [0x44c012f8013e4ed15c0300c00] (by decide +kernel))
            (source145Chunk28)
            (source145Chunk29))
          (.node (GraphRow.ofTrace masks145 5 0x1000000000000008000000000000000000000000000000000000800000000000000000020 [0x120004e714c020140100c00] (by decide +kernel))
            (source145Chunk30)
            (source145Chunk31)))))

private theorem firstChecked145 : batchFirst masks145 orbits145 sourceTable145 7 := by
  decide +kernel

private theorem secondChecked145 : batchSecond masks145 orbits145 sourceTable145 5 := by
  decide +kernel

private theorem thirdChecked145_1 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 1 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 1 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_2 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 2 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 2 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_3 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 3 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 3 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_4 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 4 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 4 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_5 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 5 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 5 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_6 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 6 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 6 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_7 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 7 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 7 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_8 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 8 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 8 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_10 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 10 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 10 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_11 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 11 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 11 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_12 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 12 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 12 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_13 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 13 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 13 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_14 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 14 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 14 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_20 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 20 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 20 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_22 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 22 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 22 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_23 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 23 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 23 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_24 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 24 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 24 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_26 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 26 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 26 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_29 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 29 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 29 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_39 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 39 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 39 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_40 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 40 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 40 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_58 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 58 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 58 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_87 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 87 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 87 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145_116 :
    ∀ w : ZMod 145, w ≠ 0 → w ≠ 116 →
      sourceTable145.has 5 (masks145.source 0 &&& masks145.source 116 &&& masks145.source w) = true := by
  decide +kernel

private theorem thirdChecked145 : batchThird masks145 orbits145 sourceTable145 4 := by
  intro z w rep h0 hz
  have cases : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 20 ∨ z = 22 ∨ z = 23 ∨ z = 24 ∨ z = 26 ∨ z = 29 ∨ z = 39 ∨ z = 40 ∨ z = 58 ∨ z = 87 ∨ z = 116 := by
    simpa only [orbits145, makeOrbits, Finset.mem_insert, Finset.mem_singleton] using rep
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdChecked145_1 w h0 hz
  · exact thirdChecked145_2 w h0 hz
  · exact thirdChecked145_3 w h0 hz
  · exact thirdChecked145_4 w h0 hz
  · exact thirdChecked145_5 w h0 hz
  · exact thirdChecked145_6 w h0 hz
  · exact thirdChecked145_7 w h0 hz
  · exact thirdChecked145_8 w h0 hz
  · exact thirdChecked145_10 w h0 hz
  · exact thirdChecked145_11 w h0 hz
  · exact thirdChecked145_12 w h0 hz
  · exact thirdChecked145_13 w h0 hz
  · exact thirdChecked145_14 w h0 hz
  · exact thirdChecked145_20 w h0 hz
  · exact thirdChecked145_22 w h0 hz
  · exact thirdChecked145_23 w h0 hz
  · exact thirdChecked145_24 w h0 hz
  · exact thirdChecked145_26 w h0 hz
  · exact thirdChecked145_29 w h0 hz
  · exact thirdChecked145_39 w h0 hz
  · exact thirdChecked145_40 w h0 hz
  · exact thirdChecked145_58 w h0 hz
  · exact thirdChecked145_87 w h0 hz
  · exact thirdChecked145_116 w h0 hz

theorem kernel145_sourceCap1 {S : Finset (ZMod 145 × Bool)} {X : Finset (ZMod 145)}
    (h : signed145.coherent S) (src : signed145.sourced X S) (sz : X.Nonempty) :
    S.card ≤ 7 :=
  sourceCap1 masks145 orbits145 7 sourceTable145.sound firstChecked145 h src sz

theorem kernel145_sourceCap2 {S : Finset (ZMod 145 × Bool)} {X : Finset (ZMod 145)}
    (h : signed145.coherent S) (src : signed145.sourced X S) (sz : 2 ≤ X.card) :
    S.card ≤ 5 :=
  sourceCap2 masks145 orbits145 5 sourceTable145.sound secondChecked145 h src sz

theorem kernel145_sourceCap3 {S : Finset (ZMod 145 × Bool)} {X : Finset (ZMod 145)}
    (h : signed145.coherent S) (src : signed145.sourced X S) (sz : 3 ≤ X.card) :
    S.card ≤ 4 :=
  sourceCap3 masks145 orbits145 4 sourceTable145.sound thirdChecked145 h src sz

end Lean214.Graph144


-- Source module: AuxGraphSources145
open Lean214.Graph144

theorem solution
    (label : ZMod 145 → Option Bool)
    (given : ∀ d, label d =
      if decide (0x100082984aa4624a1064442a1404116521a025021001245420288809208204008401459a0 / 2^(2*d.val) % 2 = 1) then some false
      else if decide (0x100082984aa4624a1064442a1404116521a025021001245420288809208204008401459a0 / 2^(2*d.val+1) % 2 = 1) then some true else none)
    (S : Finset (ZMod 145 × Bool))
    (coherent : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      label (y.1-x.1) = some y.2 ∨ label (x.1-y.1) = some x.2) :
    ∀ X : Finset (ZMod 145),
      (∀ x ∈ X, ∀ y ∈ S, label (y.1-x) = some y.2) →
      (X.Nonempty → S.card ≤ 7) ∧ (2 ≤ X.card → S.card ≤ 5) ∧
      (3 ≤ X.card → S.card ≤ 4) := by
  have eq : label = signed145.label := funext given
  subst label
  intro X hX
  exact ⟨kernel145_sourceCap1 coherent hX, kernel145_sourceCap2 coherent hX, kernel145_sourceCap3 coherent hX⟩


#print axioms solution
