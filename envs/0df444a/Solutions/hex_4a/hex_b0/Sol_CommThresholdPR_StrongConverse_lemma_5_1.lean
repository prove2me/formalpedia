-- Prove2me | solution 1 for CommThresholdPR.StrongConverse.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:44:40.92218+00:00
-- url     : https://prove2.me/submissions/113d7964-49b7-4b8e-9ace-915cc330ae1a

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto
import Definitions.hex_e9.hex_c9.Def_CommThresholdPR_StrongConverse_LibCore
import Theorems.hex_55.hex_5b.Thm_CommThresholdPR_StrongConverse_fact_2_4

-- ===== inlined module L51_A =====

/-! # CT.L51_A — generic helpers for Lemma 5.1 (owner: fork L51) -/

noncomputable section
open scoped BigOperators

namespace CommThresholdPR.StrongConverse

/-! ## PMF evaluation helpers -/
section PMFEval

theorem l51_map_apply_inj {α β : Type} (p : PMF α) (f : α → β) (hf : Function.Injective f)
    (a : α) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    rw [if_neg]
    intro h; exact hb (hf h).symm

theorem l51_map_apply_injOn {α β : Type} (p : PMF α) (f : α → β) (a : α)
    (hf : ∀ b ∈ p.support, f b = f a → b = a) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    by_cases hs : b ∈ p.support
    · rw [if_neg]; intro h; exact hb (hf b hs h.symm)
    · rw [PMF.mem_support_iff, not_not] at hs; simp [hs]

theorem l51_map_apply_eq_zero {α β : Type} (p : PMF α) (f : α → β) (b : β)
    (h : ∀ a ∈ p.support, f a ≠ b) : (p.map f) b = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.support_map]
  rintro ⟨a, ha, hab⟩; exact h a ha hab

theorem l51_bind_apply_single {α β : Type} (p : PMF α) (k : α → PMF β) (a0 : α) (b : β)
    (h : ∀ a, a ≠ a0 → k a b = 0) : (p.bind k) b = p a0 * k a0 b := by
  rw [PMF.bind_apply, tsum_eq_single a0]
  intro a ha; rw [h a ha, mul_zero]

theorem l51_sum_map {Ω Z : Type} [Fintype Ω] [Fintype Z] (p : PMF Ω) (φ : Ω → Z)
    (G : Z → ℝ) : ∑ z, ((p.map φ) z).toReal * G z = ∑ a, (p a).toReal * G (φ a) := by
  classical
  simp_rw [map_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul, Finset.sum_ite_eq]

theorem l51_sum_bind {I Ω : Type} [Fintype I] [Fintype Ω] (w : PMF I) (k : I → PMF Ω)
    (G : Ω → ℝ) : ∑ z, ((w.bind k) z).toReal * G z = ∑ i, (w i).toReal * ∑ z, (k i z).toReal * G z := by
  simp_rw [bind_apply_toReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by ring

theorem l51_prob_eq_toReal {Ω : Type} [Fintype Ω] (p : PMF Ω) (a : Ω) :
    prob p (fun w => w = a) = (p a).toReal := by
  classical
  rw [prob_def]; simp

theorem l51_map_toReal {Ω Z : Type} [Fintype Ω] (p : PMF Ω) (φ : Ω → Z) (z : Z) :
    ((p.map φ) z).toReal = prob p (fun a => φ a = z) := by
  classical
  rw [prob_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : φ a = z
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]; rfl
  · intro a _; split_ifs
    · exact p.apply_ne_top a
    · exact ENNReal.zero_ne_top

end PMFEval

/-! ## Entropy as expected log fiber mass -/
section Fiber
variable {Ω : Type} [Fintype Ω]

theorem l51_expect_log_fiber {Z : Type} [Fintype Z] (p : PMF Ω) (f : Ω → Z) :
    ∑ z, (p z).toReal * Real.logb 2 (prob p (fun w => f w = f z)) = -entropy p f := by
  rw [entropy, neg_neg]
  rw [l51_sum_map p f (fun c => Real.logb 2 ((p.map f c).toReal))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [l51_map_toReal]

theorem l51_entropy_congr_fiber {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω) (f : Ω → Z)
    (g : Ω → W) (h : ∀ w z, f w = f z ↔ g w = g z) : entropy p f = entropy p g := by
  have h1 := l51_expect_log_fiber p f
  have h2 := l51_expect_log_fiber p g
  have : (∑ z, (p z).toReal * Real.logb 2 (prob p (fun w => f w = f z))) =
      ∑ z, (p z).toReal * Real.logb 2 (prob p (fun w => g w = g z)) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 2
    exact prob_congr p (fun w _ => h w z)
  linarith

end Fiber

/-! ## Binary trees: point evaluation, lengths -/
namespace BinaryTree
variable {X Y A B : Type}

theorem l51_run_alice (k : X → PMF Bool) (l r : BinaryTree X Y A B) (x : X) (y : Y)
    (c : Bool) (L : List Bool) (ab : A × B) :
    (BinaryTree.alice k l r).run x y (c :: L, ab) =
      k x c * (if c then r else l).run x y (L, ab) := by
  classical
  simp only [BinaryTree.run]
  rw [l51_bind_apply_single _ _ c]
  · congr 1
    have := l51_map_apply_inj ((if c then r else l).run x y)
      (fun z : List Bool × A × B => (c :: z.1, z.2))
      (by intro a b h; simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
          exact Prod.ext h.1 h.2) (L, ab)
    cases c <;> simpa using this
  · intro v hv
    apply l51_map_apply_eq_zero
    intro a _ h
    simp only [Prod.mk.injEq, List.cons.injEq] at h
    exact hv h.1.1

theorem l51_run_bob (k : Y → PMF Bool) (l r : BinaryTree X Y A B) (x : X) (y : Y)
    (c : Bool) (L : List Bool) (ab : A × B) :
    (BinaryTree.bob k l r).run x y (c :: L, ab) =
      k y c * (if c then r else l).run x y (L, ab) := by
  classical
  simp only [BinaryTree.run]
  rw [l51_bind_apply_single _ _ c]
  · congr 1
    have := l51_map_apply_inj ((if c then r else l).run x y)
      (fun z : List Bool × A × B => (c :: z.1, z.2))
      (by intro a b h; simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
          exact Prod.ext h.1 h.2) (L, ab)
    cases c <;> simpa using this
  · intro v hv
    apply l51_map_apply_eq_zero
    intro a _ h
    simp only [Prod.mk.injEq, List.cons.injEq] at h
    exact hv h.1.1

theorem l51_run_leaf (pa : X → PMF A) (pb : Y → PMF B) (x : X) (y : Y) (a : A) (b : B) :
    (BinaryTree.leaf pa pb : BinaryTree X Y A B).run x y ([], a, b) = pa x a * pb y b := by
  classical
  simp only [BinaryTree.run]
  rw [l51_bind_apply_single _ _ a]
  · congr 1
    have := l51_map_apply_inj (pb y) (fun bv : B => (([] : List Bool), a, bv))
      (by intro u v h; simpa using h) b
    simpa using this
  · intro v hv
    apply l51_map_apply_eq_zero
    intro bv _ h
    simp only [Prod.mk.injEq, true_and] at h
    exact hv h.1

theorem l51_run_length (t : BinaryTree X Y A B) (x : X) (y : Y) :
    ∀ w ∈ (t.run x y).support, w.1.length ≤ t.height := by
  induction t with
  | leaf a b =>
    intro w hw
    simp only [BinaryTree.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨_, _, _, _, rfl⟩ := hw
    simp [BinaryTree.height]
  | alice k l r ihl ihr =>
    intro w hw
    simp only [BinaryTree.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨v, _, z, hz, rfl⟩ := hw
    simp only [BinaryTree.height, List.length_cons]
    cases v
    · have := ihl z (by simpa using hz); omega
    · have := ihr z (by simpa using hz); omega
  | bob k l r ihl ihr =>
    intro w hw
    simp only [BinaryTree.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨v, _, z, hz, rfl⟩ := hw
    simp only [BinaryTree.height, List.length_cons]
    cases v
    · have := ihl z (by simpa using hz); omega
    · have := ihr z (by simpa using hz); omega

end BinaryTree

/-! ## Padding and bit extraction -/
section Pad

/-- Pad a list into a fixed-length option carrier. -/
def l51pad (m : ℕ) (L : List Bool) : Fin m → Option Bool := fun j => L[j.val]?

/-- Recover the bits of a padded carrier. -/
def l51bits {m : ℕ} (τ : Fin m → Option Bool) : List Bool := (List.ofFn τ).filterMap id

theorem l51_bits_pad : ∀ (L : List Bool) (m : ℕ), L.length ≤ m → l51bits (l51pad m L) = L
  | [], m, _ => by
    simp only [l51bits]
    induction m with
    | zero => simp
    | succ m ih => simp [List.ofFn_succ, l51pad]
  | a :: L, m, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at h; omega⟩
    have ih := l51_bits_pad L m' (by simp at h; omega)
    have e : List.ofFn (l51pad (m'+1) (a::L)) = some a :: List.ofFn (l51pad m' L) := by
      rw [List.ofFn_succ]; simp only [l51pad, Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ,
        List.getElem?_cons_succ]; rfl
    simp only [l51bits] at ih ⊢
    rw [e, List.filterMap_cons_some (f := id) rfl, ih]

theorem l51_pad_inj {m : ℕ} {L1 L2 : List Bool} (h1 : L1.length ≤ m) (h2 : L2.length ≤ m)
    (h : l51pad m L1 = l51pad m L2) : L1 = L2 := by
  rw [← l51_bits_pad L1 m h1, ← l51_bits_pad L2 m h2, h]

end Pad

/-! ## Deterministic trees -/
namespace DecisionTree
variable {X Y A B : Type}

theorem l51_run_length (t : DecisionTree X Y A B) (x : X) (y : Y) :
    (t.run x y).1.length ≤ t.randomize.height := by
  induction t with
  | leaf a b => simp [DecisionTree.run]
  | alice f l r ihl ihr =>
    simp only [DecisionTree.run, DecisionTree.randomize, BinaryTree.height, List.length_cons]
    cases f x
    · simp only [Bool.false_eq_true, ↓reduceIte]; have := ihl; omega
    · simp only [↓reduceIte]; have := ihr; omega
  | bob f l r ihl ihr =>
    simp only [DecisionTree.run, DecisionTree.randomize, BinaryTree.height, List.length_cons]
    cases f y
    · simp only [Bool.false_eq_true, ↓reduceIte]; have := ihl; omega
    · simp only [↓reduceIte]; have := ihr; omega

theorem l51_prefix_free (t : DecisionTree X Y A B) (x x' : X) (y y' : Y)
    (h : (t.run x y).1 <+: (t.run x' y').1) : (t.run x y).1 = (t.run x' y').1 := by
  induction t with
  | leaf a b => simp [DecisionTree.run] at h ⊢
  | alice f l r ihl ihr =>
    simp only [DecisionTree.run] at h ⊢
    rw [List.cons_prefix_cons] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2 ⊢
    cases hb : f x' <;> rw [hb] at h2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    · rw [ihl h2]
    · rw [ihr h2]
  | bob f l r ihl ihr =>
    simp only [DecisionTree.run] at h ⊢
    rw [List.cons_prefix_cons] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2 ⊢
    cases hb : f y' <;> rw [hb] at h2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    · rw [ihl h2]
    · rw [ihr h2]

theorem l51_sendAliceList_out {C : Type} [Nonempty C] (p : X → C) (k : C → DecisionTree X Y A B)
    (x : X) (y : Y) (V : A × B) (hk : ∀ c, ((k c).run x y).2 = V) :
    ∀ l : List C, ((sendAliceList p k l).run x y).2 = V
  | [] => by simp only [sendAliceList]; exact hk _
  | c :: cs => by
    simp only [sendAliceList, DecisionTree.run]
    split_ifs
    · exact hk c
    · exact l51_sendAliceList_out p k x y V hk cs

theorem l51_sendBobList_out {C : Type} [Nonempty C] (p : Y → C) (k : C → DecisionTree X Y A B)
    (x : X) (y : Y) (V : A × B) (hk : ∀ c, ((k c).run x y).2 = V) :
    ∀ l : List C, ((sendBobList p k l).run x y).2 = V
  | [] => by simp only [sendBobList]; exact hk _
  | c :: cs => by
    simp only [sendBobList, DecisionTree.run]
    split_ifs
    · exact hk c
    · exact l51_sendBobList_out p k x y V hk cs

theorem l51_appendSelected_out {n : ℕ} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (S : Finset (Fin n)) (t : DecisionTree X Y (Fin n → A) (Fin n → B)) (x : X) (y : Y) :
    ((appendSelected S t).run x y).2 = (t.run x y).2 := by
  induction t with
  | leaf a b =>
    simp only [appendSelected]
    apply l51_sendAliceList_out
    intro c
    apply l51_sendBobList_out
    intro c'; simp [DecisionTree.run]
  | alice f l r ihl ihr =>
    simp only [appendSelected, DecisionTree.run]
    split_ifs
    · exact ihr
    · exact ihl
  | bob f l r ihl ihr =>
    simp only [appendSelected, DecisionTree.run]
    split_ifs
    · exact ihr
    · exact ihl

end DecisionTree

end CommThresholdPR.StrongConverse

-- ===== inlined module L51_B =====

/-! # CT.L51_B — the simulated tree along a fixed input (owner: fork L51) -/

noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace CommThresholdPR.StrongConverse
namespace Extraction

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty X]
  [Nonempty Y] [Nonempty A] [Nonempty B] {n : ℕ}

/-! ## Coordinate windows -/

/-- `C_k`: Alice coordinates below `k`, Bob coordinates at or above `k`. -/
def l51c (k : ℕ) (z : Inputs X Y n) : (Fin n → Option X) × (Fin n → Option Y) :=
  (fun j => if j.val < k then some (z.1 j) else none,
   fun j => if k ≤ j.val then some (z.2 j) else none)

/-- `D_k`: Alice coordinates below `k`. -/
def l51d (k : ℕ) (z : Inputs X Y n) : Fin n → Option X :=
  fun j => if j.val < k then some (z.1 j) else none

theorem l51c_eq_iff (k : ℕ) (w z : Inputs X Y n) :
    l51c k w = l51c k z ↔
      (∀ j : Fin n, j.val < k → w.1 j = z.1 j) ∧ (∀ j : Fin n, k ≤ j.val → w.2 j = z.2 j) := by
  simp only [l51c, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h1 j; simp only [hj, ↓reduceIte, Option.some.injEq] at this; exact this
    · have := h2 j; simp only [hj, ↓reduceIte, Option.some.injEq] at this; exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · split_ifs with hj
      · rw [h1 j hj]
      · rfl
    · split_ifs with hj
      · rw [h2 j hj]
      · rfl

theorem l51d_eq_iff (k : ℕ) (w z : Inputs X Y n) :
    l51d k w = l51d k z ↔ ∀ j : Fin n, j.val < k → w.1 j = z.1 j := by
  simp only [l51d, funext_iff]
  constructor
  · intro h1 j hj
    have := h1 j; simp only [hj, ↓reduceIte, Option.some.injEq] at this; exact this
  · intro h1 j
    split_ifs with hj
    · rw [h1 j hj]
    · rfl

theorem l51_pre_eq_iff (i : Fin n) (w z : Inputs X Y n) :
    pre w i = pre z i ↔ ∀ j : Fin n, j.val < i.val → w.1 j = z.1 j := by
  simp only [pre, funext_iff, Subtype.forall]
  constructor
  · intro h j hj; exact h j (Fin.lt_def.2 hj)
  · intro h j hj; exact h j (Fin.lt_def.1 hj)

theorem l51_suf_eq_iff (i : Fin n) (w z : Inputs X Y n) :
    suf w i = suf z i ↔ ∀ j : Fin n, i.val < j.val → w.2 j = z.2 j := by
  simp only [suf, funext_iff, Subtype.forall]
  constructor
  · intro h j hj; exact h j (Fin.lt_def.2 hj)
  · intro h j hj; exact h j (Fin.lt_def.1 hj)

/-- Alice's view at coordinate `i` is the window `C_{i+1}`. -/
theorem l51_aliceView_iff (i : Fin n) (w z : Inputs X Y n) :
    (w.1 i = z.1 i ∧ pre w i = pre z i ∧ suf w i = suf z i) ↔
      l51c (i.val + 1) w = l51c (i.val + 1) z := by
  rw [l51c_eq_iff, l51_pre_eq_iff, l51_suf_eq_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun j hj => ?_, fun j hj => h2 j (by omega)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact h1 j h
    · rw [show j = i from Fin.ext h]; exact h0
  · rintro ⟨h1, h2⟩
    exact ⟨h1 i (by omega), fun j hj => h1 j (by omega), fun j hj => h2 j (by omega)⟩

/-- Bob's view at coordinate `i` is the window `C_i`. -/
theorem l51_bobView_iff (i : Fin n) (w z : Inputs X Y n) :
    (w.2 i = z.2 i ∧ pre w i = pre z i ∧ suf w i = suf z i) ↔
      l51c i.val w = l51c i.val z := by
  rw [l51c_eq_iff, l51_pre_eq_iff, l51_suf_eq_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun j hj => h1 j hj, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with h | h
    · exact h2 j h
    · rw [show j = i from Fin.ext h.symm]; exact h0
  · rintro ⟨h1, h2⟩
    exact ⟨h2 i le_rfl, fun j hj => h1 j hj, fun j hj => h2 j (by omega)⟩

/-! ## Subtrees of the augmented tree -/

variable (e : Extraction X Y A B n)

/-- Transcript prefix event. -/
def l51H (h : List Bool) (z : Inputs X Y n) : Prop := h <+: (e.augmented.run z.1 z.2).1

/-- `T` is the subtree of the augmented tree reached after history `h`. -/
def l51Sub (T : DecisionTree (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (h : List Bool) : Prop :=
  ∀ w : Inputs X Y n, h <+: (e.augmented.run w.1 w.2).1 →
    e.augmented.run w.1 w.2 = (h ++ (T.run w.1 w.2).1, (T.run w.1 w.2).2)

theorem l51Sub_root : e.l51Sub e.augmented [] := by
  intro w _; simp

theorem l51Sub_alice {f : (Fin n → X) → Bool} {l r : DecisionTree (Fin n → X) (Fin n → Y)
    (Fin n → A) (Fin n → B)} {h : List Bool} (hT : e.l51Sub (.alice f l r) h) (b : Bool) :
    e.l51Sub (if b then r else l) (h ++ [b]) := by
  intro w hw
  have hw' : h <+: (e.augmented.run w.1 w.2).1 := (List.prefix_append h [b]).trans hw
  have := hT w hw'
  rw [this] at hw ⊢
  simp only [DecisionTree.run] at hw ⊢
  rw [List.prefix_append_right_inj, List.cons_prefix_cons] at hw
  obtain ⟨hb, -⟩ := hw
  rw [← hb]; cases b <;> simp

theorem l51Sub_bob {f : (Fin n → Y) → Bool} {l r : DecisionTree (Fin n → X) (Fin n → Y)
    (Fin n → A) (Fin n → B)} {h : List Bool} (hT : e.l51Sub (.bob f l r) h) (b : Bool) :
    e.l51Sub (if b then r else l) (h ++ [b]) := by
  intro w hw
  have hw' : h <+: (e.augmented.run w.1 w.2).1 := (List.prefix_append h [b]).trans hw
  have := hT w hw'
  rw [this] at hw ⊢
  simp only [DecisionTree.run] at hw ⊢
  rw [List.prefix_append_right_inj, List.cons_prefix_cons] at hw
  obtain ⟨hb, -⟩ := hw
  rw [← hb]; cases b <;> simp

theorem l51Sub_alice_next {f : (Fin n → X) → Bool} {l r : DecisionTree (Fin n → X) (Fin n → Y)
    (Fin n → A) (Fin n → B)} {h : List Bool} (hT : e.l51Sub (.alice f l r) h)
    (w : Inputs X Y n) (hw : h <+: (e.augmented.run w.1 w.2).1) (b : Bool) :
    (e.next h w = b ↔ (h ++ [b]) <+: (e.augmented.run w.1 w.2).1) ∧ e.next h w = f w.1 := by
  have := hT w hw
  simp only [next, this, DecisionTree.run]
  rw [List.prefix_append_right_inj, List.cons_prefix_cons]
  simp; exact eq_comm

theorem l51Sub_bob_next {f : (Fin n → Y) → Bool} {l r : DecisionTree (Fin n → X) (Fin n → Y)
    (Fin n → A) (Fin n → B)} {h : List Bool} (hT : e.l51Sub (.bob f l r) h)
    (w : Inputs X Y n) (hw : h <+: (e.augmented.run w.1 w.2).1) (b : Bool) :
    (e.next h w = b ↔ (h ++ [b]) <+: (e.augmented.run w.1 w.2).1) ∧ e.next h w = f w.2 := by
  have := hT w hw
  simp only [next, this, DecisionTree.run]
  rw [List.prefix_append_right_inj, List.cons_prefix_cons]
  simp; exact eq_comm

/-! ## Kernel log-sums along the path of a fixed input -/

/-- `ℓ(E) = log₂ Q(E)`. -/
def l51ell (E : Inputs X Y n → Prop) : ℝ := Real.logb 2 (prob e.Q E)

/-- Sum over Alice nodes on the path of `z0` of the log kernel ratios given window `C`. -/
def l51aSum (C : Inputs X Y n → Prop) (z0 : Inputs X Y n) :
    DecisionTree (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) → List Bool → ℝ
  | .leaf _ _, _ => 0
  | .alice f l r, h =>
      match f z0.1 with
      | true => (e.l51ell (fun z => C z ∧ e.l51H (h ++ [true]) z) -
          e.l51ell (fun z => C z ∧ e.l51H h z)) + l51aSum C z0 r (h ++ [true])
      | false => (e.l51ell (fun z => C z ∧ e.l51H (h ++ [false]) z) -
          e.l51ell (fun z => C z ∧ e.l51H h z)) + l51aSum C z0 l (h ++ [false])
  | .bob f l r, h =>
      match f z0.2 with
      | true => l51aSum C z0 r (h ++ [true])
      | false => l51aSum C z0 l (h ++ [false])

/-- Sum over Bob nodes on the path of `z0` of the log kernel ratios given window `C`. -/
def l51bSum (C : Inputs X Y n → Prop) (z0 : Inputs X Y n) :
    DecisionTree (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) → List Bool → ℝ
  | .leaf _ _, _ => 0
  | .alice f l r, h =>
      match f z0.1 with
      | true => l51bSum C z0 r (h ++ [true])
      | false => l51bSum C z0 l (h ++ [false])
  | .bob f l r, h =>
      match f z0.2 with
      | true => (e.l51ell (fun z => C z ∧ e.l51H (h ++ [true]) z) -
          e.l51ell (fun z => C z ∧ e.l51H h z)) + l51bSum C z0 r (h ++ [true])
      | false => (e.l51ell (fun z => C z ∧ e.l51H (h ++ [false]) z) -
          e.l51ell (fun z => C z ∧ e.l51H h z)) + l51bSum C z0 l (h ++ [false])

/-- Telescoping: all kernel ratios along the path multiply to `Q(C ∩ H(full))/Q(C ∩ H(h))`. -/
theorem l51_aSum_add_bSum (C : Inputs X Y n → Prop) (z0 : Inputs X Y n) :
    ∀ (T : DecisionTree (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) (h : List Bool),
      e.l51aSum C z0 T h + e.l51bSum C z0 T h =
        e.l51ell (fun z => C z ∧ e.l51H (h ++ (T.run z0.1 z0.2).1) z) -
          e.l51ell (fun z => C z ∧ e.l51H h z) := by
  intro T
  induction T with
  | leaf a b => intro h; simp [l51aSum, l51bSum, DecisionTree.run]
  | alice f l r ihl ihr =>
    intro h
    simp only [l51aSum, l51bSum, DecisionTree.run]
    cases hf : f z0.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := ihl (h ++ [false]); simp only [List.append_assoc, List.singleton_append] at this
      linarith
    · simp only [↓reduceIte]
      have := ihr (h ++ [true]); simp only [List.append_assoc, List.singleton_append] at this
      linarith
  | bob f l r ihl ihr =>
    intro h
    simp only [l51aSum, l51bSum, DecisionTree.run]
    cases hf : f z0.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := ihl (h ++ [false]); simp only [List.append_assoc, List.singleton_append] at this
      linarith
    · simp only [↓reduceIte]
      have := ihr (h ++ [true]); simp only [List.append_assoc, List.singleton_append] at this
      linarith

/-- If the window fixes Alice's whole input, Alice's kernels are trivial. -/
theorem l51_aSum_eq_zero (C : Inputs X Y n → Prop) (z0 : Inputs X Y n)
    (hC : ∀ z, C z → z.1 = z0.1) :
    ∀ (T : DecisionTree (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) (h : List Bool),
      e.l51Sub T h → e.l51aSum C z0 T h = 0 := by
  intro T
  induction T with
  | leaf a b => intro h _; simp [l51aSum]
  | alice f l r ihl ihr =>
    intro h hT
    have key : ∀ b, f z0.1 = b → e.l51ell (fun z => C z ∧ e.l51H (h ++ [b]) z) =
        e.l51ell (fun z => C z ∧ e.l51H h z) := by
      intro b hb
      unfold l51ell; congr 1
      apply prob_congr
      intro z _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (List.prefix_append h [b]).trans h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := (e.l51Sub_alice_next hT z h2 b)
        exact this.1.1 (by rw [this.2, hC z h1, hb])
    simp only [l51aSum]
    cases hf : f z0.1
    · rw [key false hf, ihl _ (by simpa using e.l51Sub_alice hT false)]; ring
    · rw [key true hf, ihr _ (by simpa using e.l51Sub_alice hT true)]; ring
  | bob f l r ihl ihr =>
    intro h hT
    simp only [l51aSum]
    cases hf : f z0.2
    · exact ihl _ (by simpa using e.l51Sub_bob hT false)
    · exact ihr _ (by simpa using e.l51Sub_bob hT true)

/-- If the window fixes Bob's whole input, Bob's kernels are trivial. -/
theorem l51_bSum_eq_zero (C : Inputs X Y n → Prop) (z0 : Inputs X Y n)
    (hC : ∀ z, C z → z.2 = z0.2) :
    ∀ (T : DecisionTree (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) (h : List Bool),
      e.l51Sub T h → e.l51bSum C z0 T h = 0 := by
  intro T
  induction T with
  | leaf a b => intro h _; simp [l51bSum]
  | alice f l r ihl ihr =>
    intro h hT
    simp only [l51bSum]
    cases hf : f z0.1
    · exact ihl _ (by simpa using e.l51Sub_alice hT false)
    · exact ihr _ (by simpa using e.l51Sub_alice hT true)
  | bob f l r ihl ihr =>
    intro h hT
    have key : ∀ b, f z0.2 = b → e.l51ell (fun z => C z ∧ e.l51H (h ++ [b]) z) =
        e.l51ell (fun z => C z ∧ e.l51H h z) := by
      intro b hb
      unfold l51ell; congr 1
      apply prob_congr
      intro z _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (List.prefix_append h [b]).trans h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := (e.l51Sub_bob_next hT z h2 b)
        exact this.1.1 (by rw [this.2, hC z h1, hb])
    simp only [l51bSum]
    cases hf : f z0.2
    · rw [key false hf, ihl _ (by simpa using e.l51Sub_bob hT false)]; ring
    · rw [key true hf, ihr _ (by simpa using e.l51Sub_bob hT true)]; ring

end Extraction
end CommThresholdPR.StrongConverse

-- ===== inlined module L51_C =====

/-! # CT.L51_C — sending a symbol, the simulated node law (owner: fork L51) -/

noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace CommThresholdPR.StrongConverse

theorem l51_bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

/-- Split a law into "equals `c`" and the conditional law away from `c`. -/
theorem l51_pmf_split {C : Type} [Fintype C] [DecidableEq C] (p : PMF C) (c : C) :
    p = (p.map (fun v => decide (v = c))).bind
      (fun v => if v then PMF.pure c else condition p (· ≠ c)) := by
  classical
  have htrue : (p.map (fun v => decide (v = c))) true = p c := by
    rw [PMF.map_apply, tsum_eq_single c]
    · simp
    · intro b hb; simp [hb]
  have hfalse : (p.map (fun v => decide (v = c))) false = ∑' v, if v ≠ c then p v else 0 := by
    rw [PMF.map_apply]; refine tsum_congr fun v => ?_; by_cases hv : v = c <;> simp [hv]
  ext a
  rw [PMF.bind_apply, tsum_bool, htrue, hfalse]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set m := ∑' v, if v ≠ c then p v else 0 with hm
  by_cases hex : ∃ z, z ≠ c ∧ z ∈ p.support
  · have hcond : condition p (· ≠ c) = p.filter {z | z ≠ c} hex := by
      unfold condition; rw [dif_pos hex]
    rw [hcond, PMF.filter_apply]
    have hsum : (∑' v, ({z | z ≠ c} : Set C).indicator p v) = m := by
      refine tsum_congr fun v => ?_; by_cases hv : v = c <;> simp [Set.indicator, hv]
    rw [hsum]
    have hne0 : m ≠ 0 := by
      obtain ⟨z, hz, hzs⟩ := hex
      intro h0
      rw [hm, ENNReal.tsum_eq_zero] at h0
      have := h0 z
      rw [if_pos hz] at this
      exact (PMF.mem_support_iff p z).1 hzs this
    have hnetop : m ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans ?_ (le_of_eq p.tsum_coe))
      exact ENNReal.tsum_le_tsum fun v => by split_ifs <;> simp
    by_cases hac : a = c
    · subst hac; simp [PMF.pure_apply, Set.indicator]
    · have hi : ({z | z ≠ c} : Set C).indicator p a = p a := by simp [Set.indicator, hac]
      rw [hi, PMF.pure_apply, if_neg hac, mul_zero, add_zero, mul_comm (p a), ← mul_assoc,
        ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
  · push Not at hex
    have hz : ∀ v, v ≠ c → p v = 0 := fun v hv => by
      by_contra h; exact hex v hv ((PMF.mem_support_iff p v).2 h)
    have hs0 : m = 0 := by
      rw [hm, ENNReal.tsum_eq_zero]; intro v; split_ifs with hv
      · exact hz v hv
      · rfl
    rw [hs0, zero_mul, zero_add]
    by_cases hac : a = c
    · subst hac; simp [PMF.pure_apply]
    · simp [PMF.pure_apply, hac, hz a hac]

namespace BinaryTree
variable {X Y A B : Type}

theorem l51_run_sendAliceList {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (k : C → BinaryTree X Y A B) (x : X) (y : Y) :
    ∀ (l : List C), l.Nodup → ∀ p : X → PMF C, (∀ c ∈ (p x).support, c ∈ l) →
      (sendAliceList k l p).run x y =
        (p x).bind (fun c => ((k c).run x y).map
          (fun w => (List.replicate (l.idxOf c) false ++ true :: w.1, w.2)))
  | [], _, p, hp => by
    obtain ⟨c, hc⟩ := (p x).support_nonempty
    exact absurd (hp c hc) (by simp)
  | c :: cs, hnd, p, hp => by
    classical
    rw [List.nodup_cons] at hnd
    obtain ⟨hc, hnd⟩ := hnd
    conv_rhs => rw [l51_pmf_split (p x) c, PMF.bind_bind]
    simp only [sendAliceList, BinaryTree.run]
    have hdec : (fun v => decide (v = c)) = (fun v => @decide (v = c) (Classical.propDecidable _)) := by
      funext v; congr 1
    rw [← hdec]
    apply l51_bind_congr_support
    intro v hv
    cases v
    · -- the false branch: positive mass away from `c`
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [PMF.mem_support_map_iff] at hv
      obtain ⟨z, hz, hzc⟩ := hv
      have hzc' : z ≠ c := by simpa using hzc
      have hpos : 0 < prob (p x) (· ≠ c) := (prob_pos_iff _ _).2 ⟨z, hz, hzc'⟩
      have hsupp : ∀ c' ∈ (condition (p x) (· ≠ c)).support, c' ∈ cs := by
        intro c' hc'
        rw [mem_support_condition _ _ hpos] at hc'
        have := hp c' hc'.1
        rcases List.mem_cons.1 this with h | h
        · exact absurd h hc'.2
        · exact h
      have ih := l51_run_sendAliceList k x y cs hnd (fun x' => condition (p x') (· ≠ c)) hsupp
      rw [ih, PMF.map_bind]
      apply l51_bind_congr_support
      intro c' hc'
      rw [mem_support_condition _ _ hpos] at hc'
      rw [PMF.map_comp]
      congr 1
      funext w
      simp only [Function.comp_apply, List.idxOf_cons_ne _ (Ne.symm hc'.2),
        List.replicate_succ, List.cons_append]
    · simp only [↓reduceIte, PMF.pure_bind]
      congr 1
      funext w
      simp [List.idxOf_cons_self]

theorem l51_run_sendAlice {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (p : X → PMF C) (k : C → BinaryTree X Y A B) (x : X) (y : Y) :
    (sendAlice p k).run x y =
      (p x).bind (fun c => ((k c).run x y).map
        (fun w => (List.replicate ((Finset.univ : Finset C).toList.idxOf c) false ++ true :: w.1,
          w.2))) := by
  unfold sendAlice
  exact l51_run_sendAliceList k x y _ (Finset.nodup_toList _) p (fun c _ => by simp)

end BinaryTree

namespace Extraction
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty X]
  [Nonempty Y] [Nonempty A] [Nonempty B] {n : ℕ}
variable (e : Extraction X Y A B n)

theorem l51_simulateNode_height (i : Fin n) (px : Prefix X i) (sy : Suffix Y i) :
    ∀ (T : DecisionTree (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) (h : List Bool),
      (e.simulateNode i px sy T h).height = T.randomize.height := by
  intro T
  induction T with
  | leaf a b => intro h; rfl
  | alice f l r ihl ihr =>
    intro h; simp only [simulateNode, BinaryTree.height, DecisionTree.randomize, ihl, ihr]
  | bob f l r ihl ihr =>
    intro h; simp only [simulateNode, BinaryTree.height, DecisionTree.randomize, ihl, ihr]

/-- Alice's output factor at a leaf history. -/
def l51kA (i : Fin n) (z0 : Inputs X Y n) (hf : List Bool) : ℝ :=
  cprob e.Q (fun z => e.outputA z i = e.outputA z0 i)
    (fun z => z.1 i = z0.1 i ∧ e.commonRow i (pre z0 i) (suf z0 i) hf z)

/-- Bob's output factor at a leaf history. -/
def l51kB (i : Fin n) (z0 : Inputs X Y n) (hf : List Bool) : ℝ :=
  cprob e.Q (fun z => e.outputB z i = e.outputB z0 i)
    (fun z => z.2 i = z0.2 i ∧ e.commonRow i (pre z0 i) (suf z0 i) hf z)

theorem l51_cprob_pos {Ω : Type} [Fintype Ω] (p : PMF Ω) (E F : Ω → Prop) (ω : Ω)
    (hω : ω ∈ p.support) (hE : E ω) (hF : F ω) : 0 < cprob p E F := by
  unfold cprob
  exact div_pos ((prob_pos_iff _ _).2 ⟨ω, hω, hE, hF⟩) ((prob_pos_iff _ _).2 ⟨ω, hω, hF⟩)

/-- The probability of the simulated node law at the path and outputs of a fixed input. -/
theorem l51_node_value (i : Fin n) (z0 : Inputs X Y n) (hz0 : z0 ∈ e.Q.support)
    (CA CB : Inputs X Y n → Prop)
    (hCA : ∀ z, CA z ↔ (z.1 i = z0.1 i ∧ pre z i = pre z0 i ∧ suf z i = suf z0 i))
    (hCB : ∀ z, CB z ↔ (z.2 i = z0.2 i ∧ pre z i = pre z0 i ∧ suf z i = suf z0 i)) :
    ∀ (T : DecisionTree (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) (h : List Bool),
      e.l51Sub T h → e.l51H h z0 →
      0 < ((e.simulateNode i (pre z0 i) (suf z0 i) T h).run (z0.1 i) (z0.2 i)
          ((T.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i)).toReal ∧
      Real.logb 2 ((e.simulateNode i (pre z0 i) (suf z0 i) T h).run (z0.1 i) (z0.2 i)
          ((T.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i)).toReal =
        e.l51aSum CA z0 T h + e.l51bSum CB z0 T h +
          Real.logb 2 (e.l51kA i z0 (h ++ (T.run z0.1 z0.2).1)) +
          Real.logb 2 (e.l51kB i z0 (h ++ (T.run z0.1 z0.2).1)) := by
  intro T
  induction T with
  | leaf a b =>
    intro h _ hz
    simp only [simulateNode, DecisionTree.run, BinaryTree.l51_run_leaf, ENNReal.toReal_mul,
      List.append_nil, l51aSum, l51bSum, zero_add]
    rw [l51_map_toReal, l51_map_toReal]
    simp only [aliceRow, bobRow]
    have hA : 0 < prob e.Q (fun z => z.1 i = z0.1 i ∧ e.commonRow i (pre z0 i) (suf z0 i) h z) :=
      (prob_pos_iff _ _).2 ⟨z0, hz0, rfl, rfl, rfl, hz⟩
    have hB : 0 < prob e.Q (fun z => z.2 i = z0.2 i ∧ e.commonRow i (pre z0 i) (suf z0 i) h z) :=
      (prob_pos_iff _ _).2 ⟨z0, hz0, rfl, rfl, rfl, hz⟩
    rw [prob_condition _ _ _ hA, prob_condition _ _ _ hB]
    have pA : 0 < e.l51kA i z0 h := l51_cprob_pos _ _ _ z0 hz0 rfl ⟨rfl, rfl, rfl, hz⟩
    have pB : 0 < e.l51kB i z0 h := l51_cprob_pos _ _ _ z0 hz0 rfl ⟨rfl, rfl, rfl, hz⟩
    refine ⟨mul_pos pA pB, ?_⟩
    exact Real.logb_mul pA.ne' pB.ne'
  | alice f l r ihl ihr =>
    intro h hT hz
    -- the kernel at this node
    have hrun := hT z0 hz
    have kern : ∀ b, f z0.1 = b →
        0 < (((e.aliceRow i (pre z0 i) (suf z0 i) h (z0.1 i)).map (e.next h)) b).toReal ∧
        Real.logb 2 (((e.aliceRow i (pre z0 i) (suf z0 i) h (z0.1 i)).map (e.next h)) b).toReal =
          e.l51ell (fun z => CA z ∧ e.l51H (h ++ [b]) z) - e.l51ell (fun z => CA z ∧ e.l51H h z) := by
      intro b hb
      rw [l51_map_toReal]
      simp only [aliceRow]
      have hE : 0 < prob e.Q (fun z => z.1 i = z0.1 i ∧ e.commonRow i (pre z0 i) (suf z0 i) h z) :=
        (prob_pos_iff _ _).2 ⟨z0, hz0, rfl, rfl, rfl, hz⟩
      rw [prob_condition _ _ _ hE]
      unfold cprob
      have e1 : prob e.Q (fun z => e.next h z = b ∧
            (z.1 i = z0.1 i ∧ e.commonRow i (pre z0 i) (suf z0 i) h z)) =
          prob e.Q (fun z => CA z ∧ e.l51H (h ++ [b]) z) := by
        apply prob_congr; intro z _
        simp only [commonRow, hCA, l51H]
        constructor
        · rintro ⟨h1, h2, h3, h4, h5⟩
          exact ⟨⟨h2, h3, h4⟩, ((e.l51Sub_alice_next hT z h5 b).1).1 h1⟩
        · rintro ⟨⟨h2, h3, h4⟩, h5⟩
          have h6 : h <+: (e.augmented.run z.1 z.2).1 := (List.prefix_append h [b]).trans h5
          exact ⟨((e.l51Sub_alice_next hT z h6 b).1).2 h5, h2, h3, h4, h6⟩
      have e2 : prob e.Q (fun z => z.1 i = z0.1 i ∧ e.commonRow i (pre z0 i) (suf z0 i) h z) =
          prob e.Q (fun z => CA z ∧ e.l51H h z) := by
        apply prob_congr; intro z _
        simp only [commonRow, hCA, l51H, and_assoc]
      rw [e1, e2]
      have hb' : e.l51H (h ++ [b]) z0 := by
        unfold l51H; rw [hrun]; simp [DecisionTree.run, hb]
      have p1 : 0 < prob e.Q (fun z => CA z ∧ e.l51H (h ++ [b]) z) :=
        (prob_pos_iff _ _).2 ⟨z0, hz0, (hCA z0).2 ⟨rfl, rfl, rfl⟩, hb'⟩
      have p2 : 0 < prob e.Q (fun z => CA z ∧ e.l51H h z) :=
        (prob_pos_iff _ _).2 ⟨z0, hz0, (hCA z0).2 ⟨rfl, rfl, rfl⟩, hz⟩
      exact ⟨div_pos p1 p2, by rw [Real.logb_div p1.ne' p2.ne']; rfl⟩
    have step : ∀ b (hb : f z0.1 = b) (child : DecisionTree (Fin n → X) (Fin n → Y)
        (Fin n → A) (Fin n → B)), child = (if b then r else l) →
        (∀ h', e.l51Sub child h' → e.l51H h' z0 →
          0 < ((e.simulateNode i (pre z0 i) (suf z0 i) child h').run (z0.1 i) (z0.2 i)
            ((child.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i)).toReal ∧
          Real.logb 2 ((e.simulateNode i (pre z0 i) (suf z0 i) child h').run (z0.1 i) (z0.2 i)
            ((child.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i)).toReal =
          e.l51aSum CA z0 child h' + e.l51bSum CB z0 child h' +
            Real.logb 2 (e.l51kA i z0 (h' ++ (child.run z0.1 z0.2).1)) +
            Real.logb 2 (e.l51kB i z0 (h' ++ (child.run z0.1 z0.2).1))) →
        0 < ((e.simulateNode i (pre z0 i) (suf z0 i) (.alice f l r) h).run (z0.1 i) (z0.2 i)
          (((DecisionTree.alice f l r).run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i)).toReal ∧
        Real.logb 2 ((e.simulateNode i (pre z0 i) (suf z0 i) (.alice f l r) h).run (z0.1 i)
          (z0.2 i) (((DecisionTree.alice f l r).run z0.1 z0.2).1, e.outputA z0 i,
            e.outputB z0 i)).toReal =
        e.l51aSum CA z0 (.alice f l r) h + e.l51bSum CB z0 (.alice f l r) h +
          Real.logb 2 (e.l51kA i z0 (h ++ ((DecisionTree.alice f l r).run z0.1 z0.2).1)) +
          Real.logb 2 (e.l51kB i z0 (h ++ ((DecisionTree.alice f l r).run z0.1 z0.2).1)) := by
      intro b hb child hchild ih
      have hsub : e.l51Sub child (h ++ [b]) := by rw [hchild]; exact e.l51Sub_alice hT b
      have hzb : e.l51H (h ++ [b]) z0 := by
        unfold l51H; rw [hrun]; simp [DecisionTree.run, hb]
      obtain ⟨ih1, ih2⟩ := ih (h ++ [b]) hsub hzb
      obtain ⟨k1, k2⟩ := kern b hb
      have hrunT : (DecisionTree.alice f l r).run z0.1 z0.2 =
          (b :: (child.run z0.1 z0.2).1, (child.run z0.1 z0.2).2) := by
        simp only [DecisionTree.run, hb, hchild]; cases b <;> rfl
      have hsim : (e.simulateNode i (pre z0 i) (suf z0 i) (.alice f l r) h).run (z0.1 i) (z0.2 i)
          (b :: (child.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i) =
          ((e.aliceRow i (pre z0 i) (suf z0 i) h (z0.1 i)).map (e.next h)) b *
          (e.simulateNode i (pre z0 i) (suf z0 i) child (h ++ [b])).run (z0.1 i) (z0.2 i)
            ((child.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i) := by
        simp only [simulateNode]
        rw [BinaryTree.l51_run_alice]
        rw [hchild]; cases b <;> rfl
      rw [hrunT, hsim, ENNReal.toReal_mul]
      refine ⟨mul_pos k1 ih1, ?_⟩
      rw [Real.logb_mul k1.ne' ih1.ne', k2, ih2]
      have ea : e.l51aSum CA z0 (.alice f l r) h =
          (e.l51ell (fun z => CA z ∧ e.l51H (h ++ [b]) z) - e.l51ell (fun z => CA z ∧ e.l51H h z)) +
            e.l51aSum CA z0 child (h ++ [b]) := by
        simp only [l51aSum]; rw [hchild]; cases b <;> simp [hb]
      have eb : e.l51bSum CB z0 (.alice f l r) h = e.l51bSum CB z0 child (h ++ [b]) := by
        simp only [l51bSum]; rw [hchild]; cases b <;> simp [hb]
      rw [ea, eb]
      simp only [List.append_assoc, List.singleton_append]
      ring
    cases hb : f z0.1
    · exact step false hb l (by simp) ihl
    · exact step true hb r (by simp) ihr
  | bob f l r ihl ihr =>
    intro h hT hz
    -- the kernel at this node
    have hrun := hT z0 hz
    have kern : ∀ b, f z0.2 = b →
        0 < (((e.bobRow i (pre z0 i) (suf z0 i) h (z0.2 i)).map (e.next h)) b).toReal ∧
        Real.logb 2 (((e.bobRow i (pre z0 i) (suf z0 i) h (z0.2 i)).map (e.next h)) b).toReal =
          e.l51ell (fun z => CB z ∧ e.l51H (h ++ [b]) z) - e.l51ell (fun z => CB z ∧ e.l51H h z) := by
      intro b hb
      rw [l51_map_toReal]
      simp only [bobRow]
      have hE : 0 < prob e.Q (fun z => z.2 i = z0.2 i ∧ e.commonRow i (pre z0 i) (suf z0 i) h z) :=
        (prob_pos_iff _ _).2 ⟨z0, hz0, rfl, rfl, rfl, hz⟩
      rw [prob_condition _ _ _ hE]
      unfold cprob
      have e1 : prob e.Q (fun z => e.next h z = b ∧
            (z.2 i = z0.2 i ∧ e.commonRow i (pre z0 i) (suf z0 i) h z)) =
          prob e.Q (fun z => CB z ∧ e.l51H (h ++ [b]) z) := by
        apply prob_congr; intro z _
        simp only [commonRow, hCB, l51H]
        constructor
        · rintro ⟨h1, h2, h3, h4, h5⟩
          exact ⟨⟨h2, h3, h4⟩, ((e.l51Sub_bob_next hT z h5 b).1).1 h1⟩
        · rintro ⟨⟨h2, h3, h4⟩, h5⟩
          have h6 : h <+: (e.augmented.run z.1 z.2).1 := (List.prefix_append h [b]).trans h5
          exact ⟨((e.l51Sub_bob_next hT z h6 b).1).2 h5, h2, h3, h4, h6⟩
      have e2 : prob e.Q (fun z => z.2 i = z0.2 i ∧ e.commonRow i (pre z0 i) (suf z0 i) h z) =
          prob e.Q (fun z => CB z ∧ e.l51H h z) := by
        apply prob_congr; intro z _
        simp only [commonRow, hCB, l51H, and_assoc]
      rw [e1, e2]
      have hb' : e.l51H (h ++ [b]) z0 := by
        unfold l51H; rw [hrun]; simp [DecisionTree.run, hb]
      have p1 : 0 < prob e.Q (fun z => CB z ∧ e.l51H (h ++ [b]) z) :=
        (prob_pos_iff _ _).2 ⟨z0, hz0, (hCB z0).2 ⟨rfl, rfl, rfl⟩, hb'⟩
      have p2 : 0 < prob e.Q (fun z => CB z ∧ e.l51H h z) :=
        (prob_pos_iff _ _).2 ⟨z0, hz0, (hCB z0).2 ⟨rfl, rfl, rfl⟩, hz⟩
      exact ⟨div_pos p1 p2, by rw [Real.logb_div p1.ne' p2.ne']; rfl⟩
    have step : ∀ b (hb : f z0.2 = b) (child : DecisionTree (Fin n → X) (Fin n → Y)
        (Fin n → A) (Fin n → B)), child = (if b then r else l) →
        (∀ h', e.l51Sub child h' → e.l51H h' z0 →
          0 < ((e.simulateNode i (pre z0 i) (suf z0 i) child h').run (z0.1 i) (z0.2 i)
            ((child.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i)).toReal ∧
          Real.logb 2 ((e.simulateNode i (pre z0 i) (suf z0 i) child h').run (z0.1 i) (z0.2 i)
            ((child.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i)).toReal =
          e.l51aSum CA z0 child h' + e.l51bSum CB z0 child h' +
            Real.logb 2 (e.l51kA i z0 (h' ++ (child.run z0.1 z0.2).1)) +
            Real.logb 2 (e.l51kB i z0 (h' ++ (child.run z0.1 z0.2).1))) →
        0 < ((e.simulateNode i (pre z0 i) (suf z0 i) (.bob f l r) h).run (z0.1 i) (z0.2 i)
          (((DecisionTree.bob f l r).run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i)).toReal ∧
        Real.logb 2 ((e.simulateNode i (pre z0 i) (suf z0 i) (.bob f l r) h).run (z0.1 i)
          (z0.2 i) (((DecisionTree.bob f l r).run z0.1 z0.2).1, e.outputA z0 i,
            e.outputB z0 i)).toReal =
        e.l51aSum CA z0 (.bob f l r) h + e.l51bSum CB z0 (.bob f l r) h +
          Real.logb 2 (e.l51kA i z0 (h ++ ((DecisionTree.bob f l r).run z0.1 z0.2).1)) +
          Real.logb 2 (e.l51kB i z0 (h ++ ((DecisionTree.bob f l r).run z0.1 z0.2).1)) := by
      intro b hb child hchild ih
      have hsub : e.l51Sub child (h ++ [b]) := by rw [hchild]; exact e.l51Sub_bob hT b
      have hzb : e.l51H (h ++ [b]) z0 := by
        unfold l51H; rw [hrun]; simp [DecisionTree.run, hb]
      obtain ⟨ih1, ih2⟩ := ih (h ++ [b]) hsub hzb
      obtain ⟨k1, k2⟩ := kern b hb
      have hrunT : (DecisionTree.bob f l r).run z0.1 z0.2 =
          (b :: (child.run z0.1 z0.2).1, (child.run z0.1 z0.2).2) := by
        simp only [DecisionTree.run, hb, hchild]; cases b <;> rfl
      have hsim : (e.simulateNode i (pre z0 i) (suf z0 i) (.bob f l r) h).run (z0.1 i) (z0.2 i)
          (b :: (child.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i) =
          ((e.bobRow i (pre z0 i) (suf z0 i) h (z0.2 i)).map (e.next h)) b *
          (e.simulateNode i (pre z0 i) (suf z0 i) child (h ++ [b])).run (z0.1 i) (z0.2 i)
            ((child.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i) := by
        simp only [simulateNode]
        rw [BinaryTree.l51_run_bob]
        rw [hchild]; cases b <;> rfl
      rw [hrunT, hsim, ENNReal.toReal_mul]
      refine ⟨mul_pos k1 ih1, ?_⟩
      rw [Real.logb_mul k1.ne' ih1.ne', k2, ih2]
      have ea : e.l51aSum CA z0 (.bob f l r) h = e.l51aSum CA z0 child (h ++ [b]) := by
        simp only [l51aSum]; rw [hchild]; cases b <;> simp [hb]
      have eb : e.l51bSum CB z0 (.bob f l r) h =
          (e.l51ell (fun z => CB z ∧ e.l51H (h ++ [b]) z) - e.l51ell (fun z => CB z ∧ e.l51H h z)) +
            e.l51bSum CB z0 child (h ++ [b]) := by
        simp only [l51bSum]; rw [hchild]; cases b <;> simp [hb]
      rw [ea, eb]
      simp only [List.append_assoc, List.singleton_append]
      ring
    cases hb : f z0.2
    · exact step false hb l (by simp) ihl
    · exact step true hb r (by simp) ihr

end Extraction
end CommThresholdPR.StrongConverse

-- ===== inlined module L51_D =====

/-! # CT.L51_D — the law of the simulation protocol on a common carrier (owner: fork L51) -/

noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace CommThresholdPR.StrongConverse
namespace Extraction

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty X]
  [Nonempty Y] [Nonempty A] [Nonempty B] {n : ℕ}
variable (e : Extraction X Y A B n) (hn : 0 < n)

/-- The suffix message kernel of Construction 5.1, step 2. -/
def l51sK (u : e.PublicData) (x : X) : PMF (Suffix Y u.1) :=
  (condition e.Q (fun z => z.1 u.1 = x ∧ pre z u.1 = u.2)).map (fun z => suf z u.1)

/-- The replayed augmented transcript and outputs. -/
def l51nodeRun (u : e.PublicData) (sy : Suffix Y u.1) (x : X) (y : Y) :
    PMF (List Bool × A × B) :=
  (e.simulateNode u.1 u.2 sy e.augmented []).run x y

/-- The simulation law, recorded on the carrier of `e.q`. -/
def l51Ppi : PMF (Record X Y A B e.Auxiliary) :=
  e.μ.bind fun xy => (e.simulationPublic hn).bind fun u => (e.l51sK u xy.1).bind fun sy =>
    (e.l51nodeRun u sy xy.1 xy.2).map fun w =>
      (⟨xy.1, xy.2, w.2.1, w.2.2, ⟨u.1, u.2, sy, l51pad _ w.1⟩⟩ : Record X Y A B e.Auxiliary)

/-- Unary codeword of a suffix value (as sent by `sendAlice`). -/
def l51enc (i : Fin n) (sy : Suffix Y i) : List Bool := by
  classical
  exact List.replicate ((Finset.univ : Finset (Suffix Y i)).toList.idxOf sy) false ++ [true]

/-- Re-encode an auxiliary value as a history of the simulation protocol. -/
def l51psi (v : e.Auxiliary) : (e.simulation hn).History :=
  ⟨Fintype.equivFin e.PublicData ⟨v.1, v.2.1⟩,
    fun j => (l51enc v.1 v.2.2.1 ++ l51bits v.2.2.2)[j.val]?⟩

/-- Decode a list of bits for public data `u`. -/
def l51dec (u : e.PublicData) (L : List Bool) : e.Auxiliary := by
  classical
  exact ⟨u.1, u.2,
    (((Finset.univ : Finset (Suffix Y u.1)).toList)[L.idxOf true]?).getD (Classical.arbitrary _),
    l51pad _ (L.drop (L.idxOf true + 1))⟩

/-- Decode a history of the simulation protocol. -/
def l51gam (v : (e.simulation hn).History) : e.Auxiliary :=
  e.l51dec ((Fintype.equivFin e.PublicData).symm v.1) (l51bits v.2)

def l51Psi (z : Record X Y A B e.Auxiliary) : Record X Y A B (e.simulation hn).History :=
  ⟨z.x, z.y, z.a, z.b, e.l51psi hn z.v⟩

theorem l51_enc_eq (i : Fin n) [DecidableEq (Suffix Y i)] (sy : Suffix Y i) :
    l51enc i sy =
      List.replicate ((Finset.univ : Finset (Suffix Y i)).toList.idxOf sy) false ++ [true] := by
  unfold l51enc
  congr
  exact Subsingleton.elim _ _

theorem l51_run_simulationTree (u : e.PublicData) (x : X) (y : Y) :
    (e.simulationTree u).run x y =
      (e.l51sK u x).bind (fun sy => (e.l51nodeRun u sy x y).map
        (fun w => (l51enc u.1 sy ++ w.1, w.2))) := by
  classical
  unfold simulationTree
  rw [BinaryTree.l51_run_sendAlice]
  unfold l51sK l51nodeRun
  congr 1; funext c; congr 1; funext w
  rw [l51_enc_eq]; simp

theorem l51_map_congr_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  unfold PMF.map
  exact l51_bind_congr_support p _ _ (fun a ha => by simp only [Function.comp_apply, h a ha])

theorem l51_nodeRun_length (u : e.PublicData) (sy : Suffix Y u.1) (x : X) (y : Y) :
    ∀ w ∈ (e.l51nodeRun u sy x y).support, w.1.length ≤ e.augmented.randomize.height := by
  intro w hw
  have := BinaryTree.l51_run_length _ x y w hw
  rwa [l51_simulateNode_height] at this

theorem l51_law_eq : (e.simulation hn).law e.μ = (e.l51Ppi hn).map (e.l51Psi hn) := by
  unfold Protocol.law l51Ppi
  rw [PMF.map_bind]
  congr 1; funext xy
  rw [PMF.map_bind]
  show ((e.simulationPublic hn).map (Fintype.equivFin e.PublicData)).bind _ = _
  erw [PMF.bind_map]
  congr 1; funext u
  show PMF.map (fun z => (⟨xy.1, xy.2, z.2.1, z.2.2, ⟨Fintype.equivFin e.PublicData u, z.1⟩⟩ :
      Record X Y A B (e.simulation hn).History))
      (PMF.map (fun z => (fun i => z.1[i.val]?, z.2))
        (((e.simulation hn).tree (Fintype.equivFin e.PublicData u)).run xy.1 xy.2)) = _
  have hr : (BinaryTree.run ((e.simulation hn).tree (Fintype.equivFin e.PublicData u)) xy.1 xy.2) =
      (fun u' : e.PublicData => (e.l51sK u' xy.1).bind (fun sy => (e.l51nodeRun u' sy xy.1 xy.2).map
        (fun w => (l51enc u'.1 sy ++ w.1, w.2)))) u := by
    exact (e.l51_run_simulationTree _ xy.1 xy.2).trans (by rw [Equiv.symm_apply_apply])
  rw [hr, PMF.map_comp, PMF.map_bind, PMF.map_bind]
  congr 1; funext sy
  rw [PMF.map_comp, PMF.map_comp]
  apply l51_map_congr_support
  intro w hw
  have hl := e.l51_nodeRun_length u sy xy.1 xy.2 w hw
  simp only [Function.comp_apply, l51Psi, l51psi]
  rw [l51_bits_pad _ _ (by omega)]

theorem l51_idxOf_enc (m : ℕ) (L : List Bool) :
    (List.replicate m false ++ true :: L).idxOf true = m := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.cons_append, List.idxOf_cons_ne _ (by simp), ih]

theorem l51_drop_enc (m : ℕ) (L : List Bool) :
    (List.replicate m false ++ true :: L).drop (m + 1) = L := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.cons_append, List.drop_succ_cons, ih]

theorem l51_getElem_idxOf {α : Type} [DecidableEq α] (l : List α) (a : α) (h : a ∈ l) :
    l[l.idxOf a]? = some a := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

theorem l51_dec_enc (u : e.PublicData) (sy : Suffix Y u.1) (L : List Bool) :
    e.l51dec u (l51enc u.1 sy ++ L) = ⟨u.1, u.2, sy, l51pad _ L⟩ := by
  classical
  unfold l51dec
  rw [l51_enc_eq]
  simp only [List.append_assoc, List.singleton_append, l51_idxOf_enc, l51_drop_enc]
  rw [l51_getElem_idxOf _ _ (by simp)]
  rfl

theorem l51_support_Ppi (ω : Record X Y A B e.Auxiliary) (hω : ω ∈ (e.l51Ppi hn).support) :
    ∃ (x : X) (y : Y) (u : e.PublicData) (sy : Suffix Y u.1) (w : List Bool × A × B),
      sy ∈ (e.l51sK u x).support ∧ w ∈ (e.l51nodeRun u sy x y).support ∧
      ω.v = ⟨u.1, u.2, sy, l51pad _ w.1⟩ := by
  unfold l51Ppi at hω
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hω
  obtain ⟨xy, -, u, -, sy, hsy, w, hw, rfl⟩ := hω
  exact ⟨xy.1, xy.2, u, sy, w, hsy, hw, rfl⟩

theorem l51_gam_psi (ω : Record X Y A B e.Auxiliary) (hω : ω ∈ (e.l51Ppi hn).support) :
    e.l51gam hn (e.l51psi hn ω.v) = ω.v := by
  obtain ⟨x, y, u, sy, w, hsy, hw, hv⟩ := e.l51_support_Ppi hn ω hω
  rw [hv]
  have hl := e.l51_nodeRun_length u sy x y w hw
  have hmem : (l51enc u.1 sy ++ w.1, w.2) ∈ ((e.simulationTree u).run x y).support := by
    rw [e.l51_run_simulationTree]
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    exact ⟨sy, hsy, w, hw, rfl⟩
  have hlen := BinaryTree.l51_run_length _ x y _ hmem
  unfold l51gam l51psi
  have hbits : l51bits (fun j : Fin (((e.simulation hn).tree
      (Fintype.equivFin e.PublicData ⟨u.1, u.2⟩)).height + 1) =>
      (l51enc u.1 sy ++ l51bits (l51pad (e.augmented.randomize.height + 1) w.1))[j.val]?) =
      l51enc u.1 sy ++ w.1 := by
    rw [l51_bits_pad w.1 _ (by omega)]
    apply l51_bits_pad
    show _ ≤ (e.simulationTree ((Fintype.equivFin e.PublicData).symm
      (Fintype.equivFin e.PublicData ⟨u.1, u.2⟩))).height + 1
    rw [Equiv.symm_apply_apply]
    show _ ≤ (e.simulationTree u).height + 1
    simp only at hlen ⊢
    omega
  simp only
  rw [hbits, Equiv.symm_apply_apply]
  exact e.l51_dec_enc u sy w.1

end Extraction
end CommThresholdPR.StrongConverse

-- ===== inlined module L42 =====

/-! # CT.L42 — milestone `lemma_4_2` (local name `ct_lemma_4_2`) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

/-! ## Deterministic trees: rectangles, locality, decoding -/
section Trees
variable {X Y A B : Type}

theorem l42_mix (t : DecisionTree X Y A B) :
    ∀ x y x' y', (t.run x y).1 = (t.run x' y').1 → (t.run x y').1 = (t.run x y).1 := by
  induction t with
  | leaf a b => intro x y x' y' _; rfl
  | alice f l r ihl ihr =>
    intro x y x' y' h
    simp only [DecisionTree.run] at h ⊢
    cases hfx : f x <;> cases hfx' : f x' <;> simp only [hfx, hfx', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · rw [ihl x y x' y' h]
    · rw [ihr x y x' y' h]
  | bob f l r ihl ihr =>
    intro x y x' y' h
    simp only [DecisionTree.run] at h ⊢
    cases hfy : f y <;> cases hfy' : f y' <;> simp only [hfy, hfy', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · rw [ihl x y x' y' h]
    · rw [ihr x y x' y' h]

theorem l42_localA (t : DecisionTree X Y A B) :
    ∀ x y y', (t.run x y).1 = (t.run x y').1 → (t.run x y).2.1 = (t.run x y').2.1 := by
  induction t with
  | leaf a b => intro x y y' _; rfl
  | alice f l r ihl ihr =>
    intro x y y' h
    simp only [DecisionTree.run] at h ⊢
    cases hfx : f x <;> simp only [hfx, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> simp at h
    · exact ihl x y y' h
    · exact ihr x y y' h
  | bob f l r ihl ihr =>
    intro x y y' h
    simp only [DecisionTree.run] at h ⊢
    cases hfy : f y <;> cases hfy' : f y' <;> simp only [hfy, hfy', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · exact ihl x y y' h
    · exact ihr x y y' h

theorem l42_localB (t : DecisionTree X Y A B) :
    ∀ x x' y, (t.run x y).1 = (t.run x' y).1 → (t.run x y).2.2 = (t.run x' y).2.2 := by
  induction t with
  | leaf a b => intro x x' y _; rfl
  | alice f l r ihl ihr =>
    intro x x' y h
    simp only [DecisionTree.run] at h ⊢
    cases hfx : f x <;> cases hfx' : f x' <;> simp only [hfx, hfx', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · exact ihl x x' y h
    · exact ihr x x' y h
  | bob f l r ihl ihr =>
    intro x x' y h
    simp only [DecisionTree.run] at h ⊢
    cases hfy : f y <;> simp only [hfy, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> simp at h
    · exact ihl x x' y h
    · exact ihr x x' y h

theorem l42_length (t : DecisionTree X Y A B) :
    ∀ x y, (t.run x y).1.length ≤ t.randomize.height := by
  induction t with
  | leaf a b => intro x y; simp [DecisionTree.run]
  | alice f l r ihl ihr =>
    intro x y
    simp only [DecisionTree.run, DecisionTree.randomize, BinaryTree.height]
    cases hfx : f x <;> simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte]
    · have := ihl x y; omega
    · have := ihr x y; omega
  | bob f l r ihl ihr =>
    intro x y
    simp only [DecisionTree.run, DecisionTree.randomize, BinaryTree.height]
    cases hfy : f y <;> simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte]
    · have := ihl x y; omega
    · have := ihr x y; omega

theorem l42_sendA_out {C : Type} [Nonempty C] (p : X → C) (k : C → DecisionTree X Y A B)
    (L : List C) (x : X) (y : Y) (h : p x ∈ L) :
    ((DecisionTree.sendAliceList p k L).run x y).2 = ((k (p x)).run x y).2 := by
  induction L with
  | nil => simp at h
  | cons c cs ih =>
    simp only [DecisionTree.sendAliceList, DecisionTree.run]
    by_cases hc : p x = c
    · simp [hc]
    · have hm : p x ∈ cs := by simpa [hc] using h
      simp [hc, ih hm]

theorem l42_sendA_tr {C : Type} [Nonempty C] (p : X → C) (k : C → DecisionTree X Y A B)
    (L : List C) (x x' : X) (y y' : Y) (h : p x ∈ L) (h' : p x' ∈ L)
    (heq : ((DecisionTree.sendAliceList p k L).run x y).1 =
      ((DecisionTree.sendAliceList p k L).run x' y').1) :
    p x = p x' ∧ ((k (p x)).run x y).1 = ((k (p x')).run x' y').1 := by
  induction L with
  | nil => simp at h
  | cons c cs ih =>
    simp only [DecisionTree.sendAliceList, DecisionTree.run] at heq
    by_cases hc : p x = c <;> by_cases hc' : p x' = c
    · simp [hc, hc'] at heq
      exact ⟨hc.trans hc'.symm, by rw [hc, hc']; exact heq⟩
    · simp [hc, hc'] at heq
    · simp [hc, hc'] at heq
    · have hm : p x ∈ cs := by simpa [hc] using h
      have hm' : p x' ∈ cs := by simpa [hc'] using h'
      simp [hc, hc'] at heq
      exact ih hm hm' heq

theorem l42_sendB_out {C : Type} [Nonempty C] (p : Y → C) (k : C → DecisionTree X Y A B)
    (L : List C) (x : X) (y : Y) (h : p y ∈ L) :
    ((DecisionTree.sendBobList p k L).run x y).2 = ((k (p y)).run x y).2 := by
  induction L with
  | nil => simp at h
  | cons c cs ih =>
    simp only [DecisionTree.sendBobList, DecisionTree.run]
    by_cases hc : p y = c
    · simp [hc]
    · have hm : p y ∈ cs := by simpa [hc] using h
      simp [hc, ih hm]

theorem l42_sendB_tr {C : Type} [Nonempty C] (p : Y → C) (k : C → DecisionTree X Y A B)
    (L : List C) (x x' : X) (y y' : Y) (h : p y ∈ L) (h' : p y' ∈ L)
    (heq : ((DecisionTree.sendBobList p k L).run x y).1 =
      ((DecisionTree.sendBobList p k L).run x' y').1) :
    p y = p y' ∧ ((k (p y)).run x y).1 = ((k (p y')).run x' y').1 := by
  induction L with
  | nil => simp at h
  | cons c cs ih =>
    simp only [DecisionTree.sendBobList, DecisionTree.run] at heq
    by_cases hc : p y = c <;> by_cases hc' : p y' = c
    · simp [hc, hc'] at heq
      exact ⟨hc.trans hc'.symm, by rw [hc, hc']; exact heq⟩
    · simp [hc, hc'] at heq
    · simp [hc, hc'] at heq
    · have hm : p y ∈ cs := by simpa [hc] using h
      have hm' : p y' ∈ cs := by simpa [hc'] using h'
      simp [hc, hc'] at heq
      exact ih hm hm' heq

variable {n : ℕ} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem l42_app_out (S : Finset (Fin n)) (t : DecisionTree X Y (Fin n → A) (Fin n → B)) :
    ∀ x y, ((DecisionTree.appendSelected S t).run x y).2 = (t.run x y).2 := by
  induction t with
  | leaf a b =>
    intro x y
    simp only [DecisionTree.appendSelected]
    rw [l42_sendA_out _ _ _ x y (Finset.mem_toList.mpr (Finset.mem_univ _)),
      l42_sendB_out _ _ _ x y (Finset.mem_toList.mpr (Finset.mem_univ _))]
  | alice f l r ihl ihr =>
    intro x y
    simp only [DecisionTree.appendSelected, DecisionTree.run]
    cases f x
    · exact ihl x y
    · exact ihr x y
  | bob f l r ihl ihr =>
    intro x y
    simp only [DecisionTree.appendSelected, DecisionTree.run]
    cases f y
    · exact ihl x y
    · exact ihr x y

theorem l42_app_dec (S : Finset (Fin n)) (t : DecisionTree X Y (Fin n → A) (Fin n → B)) :
    ∀ x y x' y', ((DecisionTree.appendSelected S t).run x y).1 =
        ((DecisionTree.appendSelected S t).run x' y').1 →
      ∀ s ∈ S, (t.run x y).2.1 s = (t.run x' y').2.1 s ∧
        (t.run x y).2.2 s = (t.run x' y').2.2 s := by
  induction t with
  | leaf a b =>
    intro x y x' y' h s hs
    simp only [DecisionTree.appendSelected] at h
    obtain ⟨hA, h2⟩ := l42_sendA_tr _ _ _ x x' y y'
      (Finset.mem_toList.mpr (Finset.mem_univ _)) (Finset.mem_toList.mpr (Finset.mem_univ _)) h
    obtain ⟨hB, _⟩ := l42_sendB_tr _ _ _ x x' y y'
      (Finset.mem_toList.mpr (Finset.mem_univ _)) (Finset.mem_toList.mpr (Finset.mem_univ _)) h2
    exact ⟨congrFun hA ⟨s, hs⟩, congrFun hB ⟨s, hs⟩⟩
  | alice f l r ihl ihr =>
    intro x y x' y' h
    simp only [DecisionTree.appendSelected, DecisionTree.run] at h ⊢
    cases hfx : f x <;> cases hfx' : f x' <;> simp only [hfx, hfx', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · exact ihl x y x' y' h
    · exact ihr x y x' y' h
  | bob f l r ihl ihr =>
    intro x y x' y' h
    simp only [DecisionTree.appendSelected, DecisionTree.run] at h ⊢
    cases hfy : f y <;> cases hfy' : f y' <;> simp only [hfy, hfy', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · exact ihl x y x' y' h
    · exact ihr x y x' y' h

end Trees

theorem l42_pad_inj {h : ℕ} (l l' : List Bool) (hl : l.length ≤ h) (hl' : l'.length ≤ h)
    (heq : (fun j : Fin (h + 1) => l[j.val]?) = (fun j => l'[j.val]?)) : l = l' := by
  apply List.ext_getElem?
  intro m
  by_cases hm : m < h + 1
  · exact congrFun heq ⟨m, hm⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## Product form of the repeated input law -/
section Product
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem l42_iidPairs_apply (μ : PMF (X × Y)) :
    ∀ (n : ℕ) (w : Fin n → X × Y), iidPairs μ n w = ∏ j, μ (w j) := by
  classical
  intro n
  induction n with
  | zero =>
    intro w
    simp only [iidPairs, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty]
    rw [if_pos (funext fun i => Fin.elim0 i)]
  | succ n ih =>
    intro w
    simp only [iidPairs]
    rw [PMF.bind_apply, Fin.prod_univ_castSucc]
    have hmap : ∀ z : Fin n → X × Y,
        (μ.map fun xy => (Fin.snoc z xy : Fin (n + 1) → X × Y)) w =
          if z = Fin.init w then μ (w (Fin.last n)) else 0 := by
      intro z
      rw [PMF.map_apply, tsum_fintype]
      by_cases hz : z = Fin.init w
      · rw [if_pos hz, Finset.sum_eq_single (w (Fin.last n))]
        · rw [if_pos]; subst hz; exact (Fin.snoc_init_self w).symm
        · intro b _ hb
          rw [if_neg]
          intro hw; apply hb; rw [hw]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hz]
        apply Finset.sum_eq_zero
        intro b _
        rw [if_neg]
        intro hw; apply hz; rw [hw]; simp
    simp_rw [hmap]
    rw [tsum_fintype, Finset.sum_eq_single (Fin.init w)]
    · rw [if_pos rfl, ih]; rfl
    · intro b _ hb; rw [if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem l42_inputPower_toReal (μ : PMF (X × Y)) (n : ℕ) (z : (Fin n → X) × (Fin n → Y)) :
    (inputPower μ n z).toReal = ∏ j, (μ (z.1 j, z.2 j)).toReal := by
  rw [← ENNReal.toReal_prod]
  congr 1
  unfold inputPower
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun j => (z.1 j, z.2 j))]
  · rw [if_pos rfl, l42_iidPairs_apply]
  · intro b _ hb
    rw [if_neg]
    intro hz; apply hb; funext j; rw [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

end Product

/-! ## Abstract factorization criterion for local outputs -/
section Abstract
variable {XS YS X Y A B V : Type} [Fintype XS] [Fintype YS] [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [Fintype V]

theorem l42_sum_rect (ex : XS → X) (ey : YS → Y) (w : X → Y → ℝ) (Φ : XS → ℝ) (Ψ : YS → ℝ)
    (x : X) (y : Y) (P1 : XS → Prop) (P2 : YS → Prop) (hP1 : ∀ xs, P1 xs → ex xs = x)
    (hP2 : ∀ ys, P2 ys → ey ys = y) [DecidablePred P1] [DecidablePred P2] :
    (∑ xs, ∑ ys, if P1 xs ∧ P2 ys then w (ex xs) (ey ys) * Φ xs * Ψ ys else 0) =
      w x y * (∑ xs, if P1 xs then Φ xs else 0) * (∑ ys, if P2 ys then Ψ ys else 0) := by
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ys _ => ?_
  by_cases h1 : P1 xs <;> by_cases h2 : P2 ys <;> simp [h1, h2, hP1 xs, hP2 ys]
  ring

theorem l42_sum_left (ex : XS → X) (ey : YS → Y) (w : X → Y → ℝ) (Φ : XS → ℝ) (Ψ : YS → ℝ)
    (x : X) (P1 : XS → Prop) (hP1 : ∀ xs, P1 xs → ex xs = x) [DecidablePred P1] :
    (∑ xs, ∑ ys, if P1 xs then w (ex xs) (ey ys) * Φ xs * Ψ ys else 0) =
      (∑ xs, if P1 xs then Φ xs else 0) * (∑ ys, w x (ey ys) * Ψ ys) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun xs _ => ?_
  refine Finset.sum_congr rfl fun ys _ => ?_
  by_cases h1 : P1 xs <;> simp [h1, hP1 xs]
  ring

theorem l42_sum_right (ex : XS → X) (ey : YS → Y) (w : X → Y → ℝ) (Φ : XS → ℝ) (Ψ : YS → ℝ)
    (y : Y) (P2 : YS → Prop) (hP2 : ∀ ys, P2 ys → ey ys = y) [DecidablePred P2] :
    (∑ xs, ∑ ys, if P2 ys then w (ex xs) (ey ys) * Φ xs * Ψ ys else 0) =
      (∑ ys, if P2 ys then Ψ ys else 0) * (∑ xs, w (ex xs) y * Φ xs) := by
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ys _ => ?_
  refine Finset.sum_congr rfl fun xs _ => ?_
  by_cases h2 : P2 ys <;> simp [h2, hP2 ys]
  ring

theorem l42_prob_eq [DecidableEq V] (Q : PMF (XS × YS)) (g : XS × YS → Record X Y A B V) (fv : XS × YS → V)
    (v : V) (ex : XS → X) (ey : YS → Y) (w : X → Y → ℝ) (Φ : XS → ℝ) (Ψ : YS → ℝ)
    (hq : ∀ z, (if fv z = v then (Q z).toReal else 0) = w (ex z.1) (ey z.2) * Φ z.1 * Ψ z.2)
    (hgv : ∀ z, (g z).v = fv z)
    (E : Record X Y A B V → Prop) (I : XS → YS → Prop) (hEv : ∀ r, E r → r.v = v)
    (hEI : ∀ z, fv z = v → (E (g z) ↔ I z.1 z.2)) [∀ xs ys, Decidable (I xs ys)] :
    prob (Q.map g) E = ∑ xs, ∑ ys, if I xs ys then w (ex xs) (ey ys) * Φ xs * Ψ ys else 0 := by
  classical
  rw [prob_map, prob_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun ys _ => ?_
  have hz := hq (xs, ys)
  by_cases hE : E (g (xs, ys))
  · have hv : fv (xs, ys) = v := by rw [← hgv]; exact hEv _ hE
    rw [if_pos hE, if_pos ((hEI _ hv).1 hE), ← hz, if_pos hv]
  · rw [if_neg hE]
    by_cases hv : fv (xs, ys) = v
    · rw [if_neg (fun hI => hE ((hEI _ hv).2 hI))]
    · rw [if_neg hv] at hz
      split_ifs <;> simp [← hz]

theorem l42_abstract [DecidableEq V] (Q : PMF (XS × YS)) (ex : XS → X) (ey : YS → Y) (fa : XS × YS → A)
    (fb : XS × YS → B) (fv : XS × YS → V) (v : V) (w : X → Y → ℝ) (Φ : XS → ℝ) (Ψ : YS → ℝ)
    (α : XS → A) (β : YS → B) (hw : ∀ x y, 0 ≤ w x y) (hΦ : ∀ xs, 0 ≤ Φ xs)
    (hΨ : ∀ ys, 0 ≤ Ψ ys)
    (hq : ∀ z, (if fv z = v then (Q z).toReal else 0) = w (ex z.1) (ey z.2) * Φ z.1 * Ψ z.2)
    (ha : ∀ z, fv z = v → fa z = α z.1) (hb : ∀ z, fv z = v → fb z = β z.2) :
    ∀ x y, 0 < prob (Q.map fun z => (⟨ex z.1, ey z.2, fa z, fb z, fv z⟩ : Record X Y A B V))
        (fun r => r.x = x ∧ r.y = y ∧ r.v = v) →
      ∀ a b,
        cprob (Q.map fun z => (⟨ex z.1, ey z.2, fa z, fb z, fv z⟩ : Record X Y A B V))
            (fun r => r.a = a ∧ r.b = b) (fun r => r.x = x ∧ r.y = y ∧ r.v = v) =
          cprob (Q.map fun z => (⟨ex z.1, ey z.2, fa z, fb z, fv z⟩ : Record X Y A B V))
              (fun r => r.a = a) (fun r => r.x = x ∧ r.v = v) *
            cprob (Q.map fun z => (⟨ex z.1, ey z.2, fa z, fb z, fv z⟩ : Record X Y A B V))
              (fun r => r.b = b) (fun r => r.y = y ∧ r.v = v) := by
  classical
  intro x y hpos a b
  set g := fun z : XS × YS => (⟨ex z.1, ey z.2, fa z, fb z, fv z⟩ : Record X Y A B V) with hg
  have hgv : ∀ z, (g z).v = fv z := fun z => rfl
  have PE := l42_prob_eq Q g fv v ex ey w Φ Ψ hq hgv
  -- the six probabilities
  have hC1 : prob (Q.map g) (fun r => r.x = x ∧ r.y = y ∧ r.v = v) =
      w x y * (∑ xs, if ex xs = x then Φ xs else 0) * (∑ ys, if ey ys = y then Ψ ys else 0) := by
    rw [PE _ (fun xs ys => ex xs = x ∧ ey ys = y) (fun r h => h.2.2)
      (fun z hz => by simp [hg, hz])]
    exact l42_sum_rect ex ey w Φ Ψ x y _ _ (fun _ h => h) (fun _ h => h)
  have hE1 : prob (Q.map g) (fun r => (r.a = a ∧ r.b = b) ∧ (r.x = x ∧ r.y = y ∧ r.v = v)) =
      w x y * (∑ xs, if α xs = a ∧ ex xs = x then Φ xs else 0) *
        (∑ ys, if β ys = b ∧ ey ys = y then Ψ ys else 0) := by
    rw [PE _ (fun xs ys => (α xs = a ∧ ex xs = x) ∧ (β ys = b ∧ ey ys = y))
      (fun r h => h.2.2.2) (fun z hz => by simp [hg, hz, ha z hz, hb z hz]; tauto)]
    exact l42_sum_rect ex ey w Φ Ψ x y _ _ (fun _ h => h.2) (fun _ h => h.2)
  have hC2 : prob (Q.map g) (fun r => r.x = x ∧ r.v = v) =
      (∑ xs, if ex xs = x then Φ xs else 0) * (∑ ys, w x (ey ys) * Ψ ys) := by
    rw [PE _ (fun xs _ => ex xs = x) (fun r h => h.2) (fun z hz => by simp [hg, hz])]
    exact l42_sum_left ex ey w Φ Ψ x _ (fun _ h => h)
  have hE2 : prob (Q.map g) (fun r => r.a = a ∧ (r.x = x ∧ r.v = v)) =
      (∑ xs, if α xs = a ∧ ex xs = x then Φ xs else 0) * (∑ ys, w x (ey ys) * Ψ ys) := by
    rw [PE _ (fun xs _ => α xs = a ∧ ex xs = x) (fun r h => h.2.2)
      (fun z hz => by simp [hg, hz, ha z hz])]
    exact l42_sum_left ex ey w Φ Ψ x _ (fun _ h => h.2)
  have hC3 : prob (Q.map g) (fun r => r.y = y ∧ r.v = v) =
      (∑ ys, if ey ys = y then Ψ ys else 0) * (∑ xs, w (ex xs) y * Φ xs) := by
    rw [PE _ (fun _ ys => ey ys = y) (fun r h => h.2) (fun z hz => by simp [hg, hz])]
    exact l42_sum_right ex ey w Φ Ψ y _ (fun _ h => h)
  have hE3 : prob (Q.map g) (fun r => r.b = b ∧ (r.y = y ∧ r.v = v)) =
      (∑ ys, if β ys = b ∧ ey ys = y then Ψ ys else 0) * (∑ xs, w (ex xs) y * Φ xs) := by
    rw [PE _ (fun _ ys => β ys = b ∧ ey ys = y) (fun r h => h.2.2)
      (fun z hz => by simp [hg, hz, hb z hz])]
    exact l42_sum_right ex ey w Φ Ψ y _ (fun _ h => h.2)
  unfold cprob
  rw [hC1, hE1, hC2, hE2, hC3, hE3]
  rw [hC1] at hpos
  set SA' := ∑ xs, if ex xs = x then Φ xs else 0
  set SB' := ∑ ys, if ey ys = y then Ψ ys else 0
  set T := ∑ ys, w x (ey ys) * Ψ ys
  set U := ∑ xs, w (ex xs) y * Φ xs
  have hSA' : 0 ≤ SA' := Finset.sum_nonneg fun xs _ => by split_ifs <;> simp [hΦ]
  have hSB' : 0 ≤ SB' := Finset.sum_nonneg fun ys _ => by split_ifs <;> simp [hΨ]
  have hwxy : 0 < w x y := by
    rcases (hw x y).lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos; simp at hpos
  have hSA'p : 0 < SA' := by
    rcases hSA'.lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos; simp at hpos
  have hSB'p : 0 < SB' := by
    rcases hSB'.lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos; simp at hpos
  have hT : w x y * SB' ≤ T := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ys _ => ?_
    by_cases h : ey ys = y
    · simp [h]
    · simp only [h, if_false, mul_zero]; exact mul_nonneg (hw _ _) (hΨ _)
  have hU : w x y * SA' ≤ U := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun xs _ => ?_
    by_cases h : ex xs = x
    · simp [h]
    · simp only [h, if_false, mul_zero]; exact mul_nonneg (hw _ _) (hΦ _)
  have hTp : 0 < T := lt_of_lt_of_le (mul_pos hwxy hSB'p) hT
  have hUp : 0 < U := lt_of_lt_of_le (mul_pos hwxy hSA'p) hU
  field_simp

end Abstract

/-! ## The extraction: factorization of the conditioned law -/
section Extraction
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B] {n : ℕ}

theorem l42_trace_eq_iff (e : Extraction X Y A B n) (z z' : Extraction.Inputs X Y n) :
    e.trace z = e.trace z' ↔
      (e.augmented.run z.1 z.2).1 = (e.augmented.run z'.1 z'.2).1 := by
  constructor
  · intro h
    exact l42_pad_inj _ _ (l42_length _ _ _) (l42_length _ _ _) h
  · intro h
    unfold Extraction.trace
    rw [h]

theorem l42_rect (e : Extraction X Y A B n) (xs xs' : Fin n → X) (ys ys' : Fin n → Y)
    (h : e.trace (xs, ys) = e.trace (xs', ys')) : e.trace (xs, ys') = e.trace (xs, ys) := by
  rw [l42_trace_eq_iff] at h ⊢
  exact l42_mix _ xs ys xs' ys' h

theorem l42_outA_local (e : Extraction X Y A B n) (xs : Fin n → X) (ys ys' : Fin n → Y)
    (h : e.trace (xs, ys) = e.trace (xs, ys')) :
    e.outputA (xs, ys) = e.outputA (xs, ys') := by
  rw [l42_trace_eq_iff] at h
  have := l42_localA e.augmented xs ys ys' h
  unfold Extraction.augmented at this
  rw [l42_app_out, l42_app_out] at this
  exact this

theorem l42_outB_local (e : Extraction X Y A B n) (xs xs' : Fin n → X) (ys : Fin n → Y)
    (h : e.trace (xs, ys) = e.trace (xs', ys)) :
    e.outputB (xs, ys) = e.outputB (xs', ys) := by
  rw [l42_trace_eq_iff] at h
  have := l42_localB e.augmented xs xs' ys h
  unfold Extraction.augmented at this
  rw [l42_app_out, l42_app_out] at this
  exact this

theorem l42_dec (e : Extraction X Y A B n) (z z' : Extraction.Inputs X Y n)
    (h : e.trace z = e.trace z') :
    ∀ s ∈ e.selected, e.outputA z s = e.outputA z' s ∧ e.outputB z s = e.outputB z' s := by
  rw [l42_trace_eq_iff] at h
  exact l42_app_dec e.selected e.tree z.1 z.2 z'.1 z'.2 h

end Extraction

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem ct_lemma_4_2 {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n)
    (R p ε : ℝ) (hsetup : e.Setup R p ε) :
    ∀ i, localOutputs (e.coordinate i) := by
  classical
  intro i
  obtain ⟨_, hp, _, _, _, _, _, _, hpS, _⟩ := hsetup
  set S := e.selected with hSdef
  set c := prob e.P (e.winsSet S) with hcdef
  have hc : 0 < c := lt_of_lt_of_le hp hpS
  intro x y v
  obtain ⟨px0, sy0, τ⟩ := v
  -- decoders of the selected outputs from the transcript
  let decA : Fin n → A := if h : ∃ z, e.trace z = τ then e.outputA h.choose else
    fun _ => Classical.arbitrary A
  let decB : Fin n → B := if h : ∃ z, e.trace z = τ then e.outputB h.choose else
    fun _ => Classical.arbitrary B
  have hdec : ∀ z, e.trace z = τ → ∀ s ∈ S, e.outputA z s = decA s ∧ e.outputB z s = decB s := by
    intro z hz s hs
    have hex : ∃ z, e.trace z = τ := ⟨z, hz⟩
    simp only [decA, decB, dif_pos hex]
    exact l42_dec e z hex.choose (hz.trans hex.choose_spec.symm) s hs
  -- per-coordinate factors
  let f : Fin n → X → Y → ℝ := fun j x' y' =>
    (e.μ (x', y')).toReal * (if j ∈ S → e.g.accepts x' y' (decA j) (decB j) then 1 else 0)
  have hf0 : ∀ j x' y', 0 ≤ f j x' y' := fun j x' y' =>
    mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  let CA : (Fin n → X) → Prop := fun xs => ∃ ys, e.trace (xs, ys) = τ
  let CB : (Fin n → Y) → Prop := fun ys => ∃ xs, e.trace (xs, ys) = τ
  let Φ : (Fin n → X) → ℝ := fun xs =>
    if (fun j : {j : Fin n // j < i} => xs j) = px0 ∧ CA xs then
      ∏ j, (if h : i < j then f j (xs j) (sy0 ⟨j, h⟩) else 1) else 0
  let Ψ : (Fin n → Y) → ℝ := fun ys =>
    if (fun j : {j : Fin n // i < j} => ys j) = sy0 ∧ CB ys then
      ∏ j, (if h : j < i then f j (px0 ⟨j, h⟩) (ys j) else 1) else 0
  let w : X → Y → ℝ := fun x' y' => c⁻¹ * f i x' y'
  let α : (Fin n → X) → A := fun xs =>
    if h : ∃ ys, e.trace (xs, ys) = τ then e.outputA (xs, h.choose) i else Classical.arbitrary A
  let β : (Fin n → Y) → B := fun ys =>
    if h : ∃ xs, e.trace (xs, ys) = τ then e.outputB (h.choose, ys) i else Classical.arbitrary B
  have hw : ∀ x' y', 0 ≤ w x' y' := fun x' y' => mul_nonneg (inv_nonneg.2 hc.le) (hf0 _ _ _)
  have hΦ : ∀ xs, 0 ≤ Φ xs := fun xs => by
    simp only [Φ]; split_ifs
    · exact Finset.prod_nonneg fun j _ => by split_ifs <;> simp [hf0]
    · exact le_rfl
  have hΨ : ∀ ys, 0 ≤ Ψ ys := fun ys => by
    simp only [Ψ]; split_ifs
    · exact Finset.prod_nonneg fun j _ => by split_ifs <;> simp [hf0]
    · exact le_rfl
  -- key factorization
  have hq : ∀ z : Extraction.Inputs X Y n,
      (if (Extraction.pre z i, Extraction.suf z i, e.trace z) = (px0, sy0, τ) then
        (e.Q z).toReal else 0) = w (z.1 i) (z.2 i) * Φ z.1 * Ψ z.2 := by
    intro z
    obtain ⟨xs, ys⟩ := z
    by_cases hV : (Extraction.pre (xs, ys) i, Extraction.suf (xs, ys) i, e.trace (xs, ys)) =
        (px0, sy0, τ)
    · rw [if_pos hV]
      simp only [Prod.mk.injEq] at hV
      obtain ⟨hpre, hsuf, htr⟩ := hV
      have hCA : CA xs := ⟨ys, htr⟩
      have hCB : CB ys := ⟨xs, htr⟩
      have hpre' : (fun j : {j : Fin n // j < i} => xs j) = px0 := hpre
      have hsuf' : (fun j : {j : Fin n // i < j} => ys j) = sy0 := hsuf
      simp only [Φ, Ψ, if_pos (And.intro hpre' hCA), if_pos (And.intro hsuf' hCB)]
      -- the conditioned mass
      have hQ : (e.Q (xs, ys)).toReal =
          c⁻¹ * ∏ j, f j (xs j) (ys j) := by
        unfold Extraction.Q
        rw [condition_apply_toReal _ _ hc]
        have hP : (e.P (xs, ys)).toReal = ∏ j, (e.μ (xs j, ys j)).toReal :=
          l42_inputPower_toReal e.μ n (xs, ys)
        have hws : e.winsSet S (xs, ys) ↔
            ∀ j, j ∈ S → e.g.accepts (xs j) (ys j) (decA j) (decB j) := by
          constructor
          · intro h j hj
            obtain ⟨h1, h2⟩ := hdec (xs, ys) htr j hj
            have := h j hj
            unfold Extraction.wins at this
            rw [h1, h2] at this; exact this
          · intro h j hj
            obtain ⟨h1, h2⟩ := hdec (xs, ys) htr j hj
            unfold Extraction.wins
            rw [h1, h2]; exact h j hj
        have hprod : ∏ j, f j (xs j) (ys j) =
            (∏ j, (e.μ (xs j, ys j)).toReal) *
              (if ∀ j, j ∈ S → e.g.accepts (xs j) (ys j) (decA j) (decB j) then 1 else 0) := by
          simp only [f]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_boole]
          simp
        rw [hprod, hP]
        by_cases hW : e.winsSet S (xs, ys)
        · rw [if_pos hW, if_pos (hws.1 hW), mul_one, div_eq_inv_mul]
        · rw [if_neg hW, if_neg (fun h => hW (hws.2 h))]; simp
      rw [hQ]
      -- split the product into three parts
      have hsplit : ∀ j, f j (xs j) (ys j) =
          (if h : i < j then f j (xs j) (sy0 ⟨j, h⟩) else 1) *
          (if h : j < i then f j (px0 ⟨j, h⟩) (ys j) else 1) *
          (if j = i then f j (xs j) (ys j) else 1) := by
        intro j
        rcases lt_trichotomy j i with hji | hji | hji
        · have hx : xs j = px0 ⟨j, hji⟩ := by rw [← hpre']
          rw [dif_neg (by omega), dif_pos hji, if_neg (by omega), hx]; ring
        · subst hji; simp
        · have hy : ys j = sy0 ⟨j, hji⟩ := by rw [← hsuf']
          rw [dif_pos hji, dif_neg (by omega), if_neg (by omega), hy]; ring
      rw [Finset.prod_congr rfl (fun j _ => hsplit j), Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp only [Finset.mem_univ, if_true, w]
      ring
    · rw [if_neg hV]
      simp only [Prod.mk.injEq, not_and] at hV
      simp only [Φ, Ψ]
      by_cases hpre : (fun j : {j : Fin n // j < i} => xs j) = px0
      · by_cases hsuf : (fun j : {j : Fin n // i < j} => ys j) = sy0
        · have htr : ¬ e.trace (xs, ys) = τ := hV hpre hsuf
          by_cases hCA : CA xs
          · by_cases hCB : CB ys
            · exfalso; apply htr
              obtain ⟨ys0, h1⟩ := hCA
              obtain ⟨xs0, h2⟩ := hCB
              rw [← h1]
              exact l42_rect e xs xs0 ys0 ys (h1.trans h2.symm)
            · rw [if_neg (show ¬ ((fun j : {j : Fin n // i < j} => ys j) = sy0 ∧ CB ys) from
                fun h => hCB h.2)]; ring
          · rw [if_neg (fun h => hCA h.2)]; ring
        · rw [if_neg (show ¬ ((fun j : {j : Fin n // i < j} => ys j) = sy0 ∧ CB ys) from
            fun h => hsuf h.1)]; ring
      · rw [if_neg (fun h => hpre h.1)]; ring
  have hα : ∀ z : Extraction.Inputs X Y n,
      (Extraction.pre z i, Extraction.suf z i, e.trace z) = (px0, sy0, τ) →
        e.outputA z i = α z.1 := by
    intro z hz
    simp only [Prod.mk.injEq] at hz
    have hex : ∃ ys, e.trace (z.1, ys) = τ := ⟨z.2, hz.2.2⟩
    simp only [α, dif_pos hex]
    rw [l42_outA_local e z.1 z.2 hex.choose (hz.2.2.trans hex.choose_spec.symm)]
  have hβ : ∀ z : Extraction.Inputs X Y n,
      (Extraction.pre z i, Extraction.suf z i, e.trace z) = (px0, sy0, τ) →
        e.outputB z i = β z.2 := by
    intro z hz
    simp only [Prod.mk.injEq] at hz
    have hex : ∃ xs, e.trace (xs, z.2) = τ := ⟨z.1, hz.2.2⟩
    simp only [β, dif_pos hex]
    rw [l42_outB_local e z.1 hex.choose z.2 (hz.2.2.trans hex.choose_spec.symm)]
  exact l42_abstract e.Q (fun xs => xs i) (fun ys => ys i) (fun z => e.outputA z i)
    (fun z => e.outputB z i) (fun z => (Extraction.pre z i, Extraction.suf z i, e.trace z))
    (px0, sy0, τ) w Φ Ψ α β hw hΦ hΨ hq hα hβ x y

end CommThresholdPR.StrongConverse

-- ===== inlined module L51_E =====

/-! # CT.L51_E — point values of `q` and of the simulation law (owner: fork L51) -/

noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace CommThresholdPR.StrongConverse
namespace Extraction

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty X]
  [Nonempty Y] [Nonempty A] [Nonempty B] {n : ℕ}
variable (e : Extraction X Y A B n) (hn : 0 < n)

/-- The record of the `i`-th coordinate of an input. -/
def l51om (i : Fin n) (z : Inputs X Y n) : Record X Y A B e.Auxiliary :=
  ⟨z.1 i, z.2 i, e.outputA z i, e.outputB z i, ⟨i, pre z i, suf z i, e.trace z⟩⟩

theorem l51_q_eq : e.q hn = (uniformIndex n hn).bind (fun i => e.Q.map (e.l51om i)) := by
  unfold q coordinate
  congr 1; funext i
  rw [PMF.map_comp]; rfl

theorem l51_unif_toReal (i : Fin n) : ((uniformIndex n hn) i).toReal = 1 / n := by
  unfold uniformIndex
  simp [PMF.uniformOfFintype_apply]

theorem l51_q_point (i : Fin n) (z0 : Inputs X Y n) :
    (e.q hn (e.l51om i z0)).toReal =
      (1 / n) * prob e.Q (fun w => e.l51om i w = e.l51om i z0) := by
  rw [l51_q_eq, l51_bind_apply_single _ _ i, ENNReal.toReal_mul, l51_unif_toReal,
    l51_map_toReal]
  intro j hj
  apply l51_map_apply_eq_zero
  intro w _ h
  exact hj (congrArg (fun r : Record X Y A B e.Auxiliary => r.v.1) h)

theorem l51_simPub_point (i : Fin n) (z0 : Inputs X Y n) :
    ((e.simulationPublic hn) ⟨i, pre z0 i⟩).toReal =
      (1 / n) * prob e.Q (fun w => pre w i = pre z0 i) := by
  unfold simulationPublic
  rw [l51_bind_apply_single _ _ i, ENNReal.toReal_mul, l51_unif_toReal, l51_map_toReal]
  · congr 1
    apply prob_congr
    intro w _
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  · intro j hj
    apply l51_map_apply_eq_zero
    intro w _ h
    exact hj (congrArg Sigma.fst h)

theorem l51_sK_point (i : Fin n) (z0 : Inputs X Y n) (hz0 : z0 ∈ e.Q.support) :
    ((e.l51sK ⟨i, pre z0 i⟩ (z0.1 i)) (suf z0 i)).toReal =
      prob e.Q (fun w => w.1 i = z0.1 i ∧ pre w i = pre z0 i ∧ suf w i = suf z0 i) /
        prob e.Q (fun w => w.1 i = z0.1 i ∧ pre w i = pre z0 i) := by
  unfold l51sK
  have hpos : 0 < prob e.Q (fun w => w.1 i = z0.1 i ∧ pre w i = pre z0 i) :=
    (prob_pos_iff _ _).2 ⟨z0, hz0, rfl, rfl⟩
  rw [l51_map_toReal]
  simp only
  rw [prob_condition _ _ _ hpos]
  unfold cprob
  congr 1
  apply prob_congr
  intro w _
  tauto

/-- The canonical node value at the path of `z0`. -/
def l51w0 (i : Fin n) (z0 : Inputs X Y n) : List Bool × A × B :=
  ((e.augmented.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i)

theorem l51_Ppi_point (i : Fin n) (z0 : Inputs X Y n) :
    (e.l51Ppi hn (e.l51om i z0)).toReal =
      (e.μ (z0.1 i, z0.2 i)).toReal * ((e.simulationPublic hn) ⟨i, pre z0 i⟩).toReal *
        ((e.l51sK ⟨i, pre z0 i⟩ (z0.1 i)) (suf z0 i)).toReal *
        (e.l51nodeRun ⟨i, pre z0 i⟩ (suf z0 i) (z0.1 i) (z0.2 i) (e.l51w0 i z0)).toReal := by
  unfold l51Ppi
  rw [l51_bind_apply_single _ _ (z0.1 i, z0.2 i)]
  · rw [l51_bind_apply_single _ _ ⟨i, pre z0 i⟩]
    · rw [l51_bind_apply_single _ _ (suf z0 i)]
      · have hR : e.l51om i z0 = (fun w : List Bool × A × B =>
            (⟨z0.1 i, z0.2 i, w.2.1, w.2.2, ⟨i, pre z0 i, suf z0 i,
              l51pad (e.augmented.randomize.height + 1) w.1⟩⟩ : Record X Y A B e.Auxiliary))
            (e.l51w0 i z0) := rfl
        simp only
        rw [hR, l51_map_apply_injOn]
        · simp only [ENNReal.toReal_mul, mul_assoc]
        · intro w hw hRw
          have hl := e.l51_nodeRun_length _ _ _ _ w hw
          have hl0 := DecisionTree.l51_run_length e.augmented z0.1 z0.2
          have hv := congrArg (fun r : Record X Y A B e.Auxiliary => r.v.2.2.2) hRw
          have ha := congrArg (fun r : Record X Y A B e.Auxiliary => r.a) hRw
          have hb := congrArg (fun r : Record X Y A B e.Auxiliary => r.b) hRw
          simp only at hv ha hb
          have h1 : w.1 = (e.l51w0 i z0).1 := l51_pad_inj (by omega) (by simp [l51w0]; omega) hv
          exact Prod.ext h1 (Prod.ext ha hb)
      · intro sy hsy
        rw [PMF.apply_eq_zero_iff]
        intro hm
        simp only [PMF.mem_support_map_iff] at hm
        obtain ⟨w, -, hw⟩ := hm
        have := congrArg (fun r : Record X Y A B e.Auxiliary => r.v) hw
        simp only [l51om, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at this
        exact hsy this.1
    · intro u hu
      rw [PMF.apply_eq_zero_iff]
      intro hm
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
      obtain ⟨sy, -, w, -, hw⟩ := hm
      have := congrArg (fun r : Record X Y A B e.Auxiliary => (⟨r.v.1, r.v.2.1⟩ : e.PublicData)) hw
      exact hu this
  · intro xy hxy
    rw [PMF.apply_eq_zero_iff]
    intro hm
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
    obtain ⟨u, -, sy, -, w, -, hw⟩ := hm
    exact hxy (Prod.ext (congrArg Record.x hw) (congrArg Record.y hw))

end Extraction
end CommThresholdPR.StrongConverse

-- ===== inlined module L51_F =====

/-! # CT.L51_F — the per-coordinate log-likelihood identity (owner: fork L51) -/

noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace CommThresholdPR.StrongConverse
namespace Extraction

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty X]
  [Nonempty Y] [Nonempty A] [Nonempty B] {n : ℕ}
variable (e : Extraction X Y A B n) (hn : 0 < n)

/-- `f_k = (C_{k+1}, C_k, trace)`. -/
def l51f (k : ℕ) (w : Inputs X Y n) :
    ((Fin n → Option X) × (Fin n → Option Y)) × ((Fin n → Option X) × (Fin n → Option Y)) ×
      e.AugTrace :=
  (l51c (k + 1) w, l51c k w, e.trace w)

theorem l51_pre_iff_d (i : Fin n) (w z : Inputs X Y n) :
    pre w i = pre z i ↔ l51d i.val w = l51d i.val z := by
  rw [l51_pre_eq_iff, l51d_eq_iff]

theorem l51_cnd_iff_d (i : Fin n) (w z : Inputs X Y n) :
    (w.1 i = z.1 i ∧ pre w i = pre z i) ↔ l51d (i.val + 1) w = l51d (i.val + 1) z := by
  rw [l51_pre_eq_iff, l51d_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact h2 j hj
    · have : j = i := Fin.ext hj
      subst this; exact h1
  · intro h
    exact ⟨h i (Nat.lt_succ_self _), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

theorem l51_full_iff (z0 w : Inputs X Y n) :
    ((e.augmented.run z0.1 z0.2).1 <+: (e.augmented.run w.1 w.2).1) ↔ e.trace w = e.trace z0 := by
  rw [l42_trace_eq_iff e w z0]
  constructor
  · intro h; exact (DecisionTree.l51_prefix_free _ _ _ _ _ h).symm
  · intro h; rw [h]

theorem l51_cprob_coord (i : Fin n) (E F : Record X Y A B (Prefix X i × Suffix Y i × e.AugTrace) → Prop) :
    cprob (e.coordinate i) E F =
      cprob e.Q (fun w => E ⟨w.1 i, w.2 i, e.outputA w i, e.outputB w i, (pre w i, suf w i, e.trace w)⟩)
        (fun w => F ⟨w.1 i, w.2 i, e.outputA w i, e.outputB w i, (pre w i, suf w i, e.trace w)⟩) := by
  unfold cprob coordinate
  rw [prob_map, prob_map]

theorem l51_kAkB (i : Fin n) (z0 : Inputs X Y n) (hz0 : z0 ∈ e.Q.support)
    (hloc : localOutputs (e.coordinate i)) :
    e.l51kA i z0 (e.augmented.run z0.1 z0.2).1 * e.l51kB i z0 (e.augmented.run z0.1 z0.2).1 =
      prob e.Q (fun w => e.l51om i w = e.l51om i z0) /
        prob e.Q (fun w => e.l51f i.val w = e.l51f i.val z0) := by
  have hpos : 0 < prob (e.coordinate i) (fun z => z.x = z0.1 i ∧ z.y = z0.2 i ∧
      z.v = (pre z0 i, suf z0 i, e.trace z0)) := by
    unfold coordinate
    rw [prob_map]
    exact (prob_pos_iff _ _).2 ⟨z0, hz0, rfl, rfl, rfl⟩
  have h := hloc _ _ _ hpos (e.outputA z0 i) (e.outputB z0 i)
  rw [l51_cprob_coord, l51_cprob_coord, l51_cprob_coord] at h
  unfold l51kA l51kB
  have e1 : cprob e.Q (fun z => e.outputA z i = e.outputA z0 i)
      (fun z => z.1 i = z0.1 i ∧ e.commonRow i (pre z0 i) (suf z0 i)
        (e.augmented.run z0.1 z0.2).1 z) =
      cprob e.Q (fun w => e.outputA w i = e.outputA z0 i)
        (fun w => w.1 i = z0.1 i ∧ (pre w i, suf w i, e.trace w) = (pre z0 i, suf z0 i, e.trace z0)) := by
    unfold cprob commonRow
    congr 1 <;> apply prob_congr <;> intro w _ <;>
      simp only [Prod.mk.injEq, e.l51_full_iff z0 w]
  have e2 : cprob e.Q (fun z => e.outputB z i = e.outputB z0 i)
      (fun z => z.2 i = z0.2 i ∧ e.commonRow i (pre z0 i) (suf z0 i)
        (e.augmented.run z0.1 z0.2).1 z) =
      cprob e.Q (fun w => e.outputB w i = e.outputB z0 i)
        (fun w => w.2 i = z0.2 i ∧ (pre w i, suf w i, e.trace w) = (pre z0 i, suf z0 i, e.trace z0)) := by
    unfold cprob commonRow
    congr 1 <;> apply prob_congr <;> intro w _ <;>
      simp only [Prod.mk.injEq, e.l51_full_iff z0 w]
  rw [e1, e2, ← h]
  unfold cprob
  congr 1
  · apply prob_congr; intro w _
    simp only [l51om, Record.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and]
    tauto
  · apply prob_congr; intro w _
    have hA := l51_aliceView_iff i w z0
    have hB := l51_bobView_iff i w z0
    simp only [l51f, Prod.mk.injEq]
    tauto


theorem l51_supp_condition {Ω : Type} (p : PMF Ω) (E : Ω → Prop) (z : Ω)
    (hz : z ∈ (condition p E).support) : z ∈ p.support := by
  classical
  unfold condition at hz
  split_ifs at hz with h
  · rw [PMF.support_filter] at hz
    exact hz.2
  · exact hz

theorem l51_mu_pos (i : Fin n) (z0 : Inputs X Y n) (hz0 : z0 ∈ e.Q.support) :
    0 < (e.μ (z0.1 i, z0.2 i)).toReal := by
  have hP : z0 ∈ e.P.support := l51_supp_condition _ _ _ hz0
  rw [mem_support_iff_toReal_pos] at hP
  unfold P at hP
  rw [l42_inputPower_toReal] at hP
  rcases (ENNReal.toReal_nonneg (a := e.μ (z0.1 i, z0.2 i))).eq_or_lt with h | h
  · exfalso
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h.symm] at hP
    exact lt_irrefl _ hP
  · exact h

theorem l51_diff_point (i : Fin n) (z0 : Inputs X Y n) (hz0 : z0 ∈ e.Q.support)
    (hloc : localOutputs (e.coordinate i)) :
    Real.logb 2 (e.q hn (e.l51om i z0)).toReal - Real.logb 2 (e.l51Ppi hn (e.l51om i z0)).toReal =
      e.l51ell (fun w => e.l51f i.val w = e.l51f i.val z0) -
        Real.logb 2 (e.μ (z0.1 i, z0.2 i)).toReal -
        e.l51ell (fun w => l51d i.val w = l51d i.val z0) -
        e.l51ell (fun w => l51c (i.val + 1) w = l51c (i.val + 1) z0) +
        e.l51ell (fun w => l51d (i.val + 1) w = l51d (i.val + 1) z0) -
        e.l51aSum (fun w => l51c (i.val + 1) w = l51c (i.val + 1) z0) z0 e.augmented [] -
        e.l51bSum (fun w => l51c i.val w = l51c i.val z0) z0 e.augmented [] := by
  classical
  obtain ⟨hNpos, hN⟩ := e.l51_node_value i z0 hz0
    (fun w => l51c (i.val + 1) w = l51c (i.val + 1) z0) (fun w => l51c i.val w = l51c i.val z0)
    (fun w => (l51_aliceView_iff i w z0).symm) (fun w => (l51_bobView_iff i w z0).symm)
    e.augmented [] e.l51Sub_root (List.nil_prefix)
  simp only [List.nil_append] at hN
  have hkk := e.l51_kAkB i z0 hz0 hloc
  have hkA : 0 < e.l51kA i z0 (e.augmented.run z0.1 z0.2).1 := by
    unfold l51kA
    exact l51_cprob_pos _ _ _ z0 hz0 rfl ⟨rfl, rfl, rfl, List.prefix_refl _⟩
  have hkB : 0 < e.l51kB i z0 (e.augmented.run z0.1 z0.2).1 := by
    unfold l51kB
    exact l51_cprob_pos _ _ _ z0 hz0 rfl ⟨rfl, rfl, rfl, List.prefix_refl _⟩
  have hNv : (e.l51nodeRun ⟨i, pre z0 i⟩ (suf z0 i) (z0.1 i) (z0.2 i) (e.l51w0 i z0)).toReal =
      ((e.simulateNode i (pre z0 i) (suf z0 i) e.augmented []).run (z0.1 i) (z0.2 i)
        ((e.augmented.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i)).toReal := rfl
  rw [l51_q_point, l51_Ppi_point, l51_simPub_point, l51_sK_point _ _ _ hz0, hNv]
  have hD : prob e.Q (fun w => pre w i = pre z0 i) =
      prob e.Q (fun w => l51d i.val w = l51d i.val z0) :=
    prob_congr _ fun w _ => l51_pre_iff_d i w z0
  have hCA : prob e.Q (fun w => w.1 i = z0.1 i ∧ pre w i = pre z0 i ∧ suf w i = suf z0 i) =
      prob e.Q (fun w => l51c (i.val + 1) w = l51c (i.val + 1) z0) :=
    prob_congr _ fun w _ => l51_aliceView_iff i w z0
  have hCn : prob e.Q (fun w => w.1 i = z0.1 i ∧ pre w i = pre z0 i) =
      prob e.Q (fun w => l51d (i.val + 1) w = l51d (i.val + 1) z0) :=
    prob_congr _ fun w _ => l51_cnd_iff_d i w z0
  rw [hD, hCA, hCn]
  have pos : ∀ E : Inputs X Y n → Prop, E z0 → 0 < prob e.Q E :=
    fun E hE => (prob_pos_iff _ _).2 ⟨z0, hz0, hE⟩
  have pOM := pos (fun w => e.l51om i w = e.l51om i z0) rfl
  have pF := pos (fun w => e.l51f i.val w = e.l51f i.val z0) rfl
  have pD := pos (fun w => l51d i.val w = l51d i.val z0) rfl
  have pCA := pos (fun w => l51c (i.val + 1) w = l51c (i.val + 1) z0) rfl
  have pCn := pos (fun w => l51d (i.val + 1) w = l51d (i.val + 1) z0) rfl
  have pmu := e.l51_mu_pos i z0 hz0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < 1 / n := by positivity
  unfold l51ell
  have hlogk : Real.logb 2 (e.l51kA i z0 (e.augmented.run z0.1 z0.2).1) +
      Real.logb 2 (e.l51kB i z0 (e.augmented.run z0.1 z0.2).1) =
      Real.logb 2 (prob e.Q (fun w => e.l51om i w = e.l51om i z0)) -
        Real.logb 2 (prob e.Q (fun w => e.l51f i.val w = e.l51f i.val z0)) := by
    rw [← Real.logb_mul hkA.ne' hkB.ne', hkk, Real.logb_div pOM.ne' pF.ne']
  rw [Real.logb_mul hn'.ne' pOM.ne', Real.logb_mul (by positivity) hNpos.ne',
    Real.logb_mul (by positivity) (div_pos pCA pCn).ne', Real.logb_mul pmu.ne' (by positivity),
    Real.logb_mul hn'.ne' pD.ne', Real.logb_div pCA.ne' pCn.ne', hN]
  unfold l51ell at hlogk
  linarith

end Extraction
end CommThresholdPR.StrongConverse

-- ===== inlined module L51_G =====

/-! # CT.L51_G — summing the log-likelihood identity over coordinates (owner: fork L51) -/

noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace CommThresholdPR.StrongConverse
namespace Extraction

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty X]
  [Nonempty Y] [Nonempty A] [Nonempty B] {n : ℕ}
variable (e : Extraction X Y A B n) (hn : 0 < n)

/-- `g_k = (C_k, trace)`. -/
def l51g (k : ℕ) (w : Inputs X Y n) : ((Fin n → Option X) × (Fin n → Option Y)) × e.AugTrace :=
  (l51c k w, e.trace w)

def l51F (z0 : Inputs X Y n) (k : ℕ) : ℝ := e.l51ell (fun w => e.l51f k w = e.l51f k z0)
def l51G (z0 : Inputs X Y n) (k : ℕ) : ℝ := e.l51ell (fun w => e.l51g k w = e.l51g k z0)
def l51Cw (z0 : Inputs X Y n) (k : ℕ) : ℝ := e.l51ell (fun w => l51c k w = l51c k z0)
def l51Dd (z0 : Inputs X Y n) (k : ℕ) : ℝ := e.l51ell (fun w => l51d k w = l51d k z0)
def l51a (z0 : Inputs X Y n) (k : ℕ) : ℝ :=
  e.l51aSum (fun w => l51c k w = l51c k z0) z0 e.augmented []
def l51b (z0 : Inputs X Y n) (k : ℕ) : ℝ :=
  e.l51bSum (fun w => l51c k w = l51c k z0) z0 e.augmented []

theorem l51_ab (z0 : Inputs X Y n) (k : ℕ) :
    e.l51a z0 k + e.l51b z0 k = e.l51G z0 k - e.l51Cw z0 k := by
  unfold l51a l51b
  rw [l51_aSum_add_bSum]
  unfold l51G l51Cw l51ell
  congr 2
  · apply prob_congr; intro w _
    simp only [List.nil_append, l51H, e.l51_full_iff z0 w, l51g, Prod.mk.injEq]
  · apply prob_congr; intro w _
    simp only [l51H, List.nil_prefix, and_true]

theorem l51_a_n (z0 : Inputs X Y n) : e.l51a z0 n = 0 := by
  unfold l51a
  apply l51_aSum_eq_zero _ _ _ (fun w hw => ?_) _ _ e.l51Sub_root
  rw [l51c_eq_iff] at hw
  funext j; exact hw.1 j j.isLt

theorem l51_b_0 (z0 : Inputs X Y n) : e.l51b z0 0 = 0 := by
  unfold l51b
  apply l51_bSum_eq_zero _ _ _ (fun w hw => ?_) _ _ e.l51Sub_root
  rw [l51c_eq_iff] at hw
  funext j; exact hw.2 j (Nat.zero_le _)

theorem l51_D0 (z0 : Inputs X Y n) : e.l51Dd z0 0 = 0 := by
  unfold l51Dd l51ell
  rw [prob_congr _ (F := fun _ => True) (fun w _ => by
    simp only [iff_true, l51d_eq_iff]; intro j hj; omega), prob_true]
  simp

theorem l51_Dn (z0 : Inputs X Y n) : e.l51Dd z0 n = e.l51Cw z0 n := by
  unfold l51Dd l51Cw l51ell
  congr 1
  apply prob_congr; intro w _
  rw [l51d_eq_iff, l51c_eq_iff]
  constructor
  · intro h; exact ⟨h, fun j hj => absurd j.isLt (by omega)⟩
  · intro h; exact h.1

theorem l51_logP (z0 : Inputs X Y n) (hz0 : z0 ∈ e.Q.support) :
    ∑ i : Fin n, Real.logb 2 (e.μ (z0.1 i, z0.2 i)).toReal = Real.logb 2 (e.P z0).toReal := by
  unfold P
  rw [l42_inputPower_toReal]
  simp only [Real.logb]
  rw [Real.log_prod (fun i _ => (e.l51_mu_pos i z0 hz0).ne'), Finset.sum_div]

theorem l51_sum_diff (z0 : Inputs X Y n) (hz0 : z0 ∈ e.Q.support)
    (hloc : ∀ i, localOutputs (e.coordinate i)) :
    ∑ i : Fin n, (Real.logb 2 (e.q hn (e.l51om i z0)).toReal -
        Real.logb 2 (e.l51Ppi hn (e.l51om i z0)).toReal) =
      ∑ k ∈ Finset.range n, e.l51F z0 k - Real.logb 2 (e.P z0).toReal -
        ∑ k ∈ Finset.range n, e.l51G z0 k + e.l51G z0 0 := by
  have hpt : ∀ i : Fin n, Real.logb 2 (e.q hn (e.l51om i z0)).toReal -
      Real.logb 2 (e.l51Ppi hn (e.l51om i z0)).toReal =
      (fun k : ℕ => e.l51F z0 k - e.l51Dd z0 k - e.l51Cw z0 (k + 1) + e.l51Dd z0 (k + 1) -
        e.l51a z0 (k + 1) - e.l51b z0 k) i.val - Real.logb 2 (e.μ (z0.1 i, z0.2 i)).toReal := by
    intro i
    rw [e.l51_diff_point hn i z0 hz0 (hloc i)]
    simp only [l51F, l51Dd, l51Cw, l51a, l51b]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, e.l51_logP z0 hz0,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => e.l51F z0 k - e.l51Dd z0 k - e.l51Cw z0 (k + 1) +
      e.l51Dd z0 (k + 1) - e.l51a z0 (k + 1) - e.l51b z0 k) n]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hD : ∑ k ∈ Finset.range n, e.l51Dd z0 (k + 1) - ∑ k ∈ Finset.range n, e.l51Dd z0 k =
      e.l51Dd z0 n - e.l51Dd z0 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub]
  have hb : ∑ k ∈ Finset.range n, e.l51b z0 (k + 1) - ∑ k ∈ Finset.range n, e.l51b z0 k =
      e.l51b z0 n - e.l51b z0 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub]
  have ha : ∑ k ∈ Finset.range n, e.l51a z0 (k + 1) =
      ∑ k ∈ Finset.range n, e.l51G z0 (k + 1) - ∑ k ∈ Finset.range n, e.l51Cw z0 (k + 1) -
        ∑ k ∈ Finset.range n, e.l51b z0 (k + 1) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := e.l51_ab z0 (k + 1); linarith
  have hG : ∑ k ∈ Finset.range n, e.l51G z0 (k + 1) =
      ∑ k ∈ Finset.range n, e.l51G z0 k + e.l51G z0 n - e.l51G z0 0 := by
    have h1 := Finset.sum_range_succ (fun k => e.l51G z0 k) n
    have h2 := Finset.sum_range_succ' (fun k => e.l51G z0 k) n
    linarith
  have hbn : e.l51b z0 n = e.l51G z0 n - e.l51Cw z0 n := by
    have := e.l51_ab z0 n; rw [e.l51_a_n] at this; linarith
  have := e.l51_b_0 z0
  have := e.l51_D0 z0
  have := e.l51_Dn z0
  linarith

end Extraction
end CommThresholdPR.StrongConverse

-- ===== inlined module L51_H =====

/-! # CT.L51_H — the divergence bound `D(q ‖ P_π) ≤ log(1/p)/n` (owner: fork L51) -/

noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace CommThresholdPR.StrongConverse
namespace Extraction

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty X]
  [Nonempty Y] [Nonempty A] [Nonempty B] {n : ℕ}
variable (e : Extraction X Y A B n) (hn : 0 < n)

/-- `U_m = (X_{<m}, Y, trace)`. -/
def l51U (m : ℕ) (w : Inputs X Y n) : (Fin n → Option X) × (Fin n → Y) × e.AugTrace :=
  (l51d m w, w.2, e.trace w)

theorem l51_ssa_step (m : ℕ) :
    entropy e.Q (e.l51U (m + 1)) + entropy e.Q (e.l51g m) ≤
      entropy e.Q (e.l51U m) + entropy e.Q (e.l51f m) := by
  have h := entropy_ssa e.Q (fun w => l51d (m + 1) w) (fun w => w.2) (e.l51g m)
  have e1 : entropy e.Q (fun w => (l51d (m + 1) w, w.2, e.l51g m w)) = entropy e.Q (e.l51U (m + 1)) := by
    apply l51_entropy_congr_fiber
    intro w z
    simp only [l51U, l51g, Prod.mk.injEq, l51c_eq_iff, l51d_eq_iff]
    constructor
    · rintro ⟨h1, h2, _, h5⟩; exact ⟨h1, h2, h5⟩
    · rintro ⟨h1, h2, h5⟩
      exact ⟨h1, h2, ⟨fun j hj => h1 j (by omega), fun j _ => by rw [h2]⟩, h5⟩
  have e2 : entropy e.Q (fun w => (l51d (m + 1) w, e.l51g m w)) = entropy e.Q (e.l51f m) := by
    apply l51_entropy_congr_fiber
    intro w z
    simp only [l51f, l51g, Prod.mk.injEq, l51c_eq_iff, l51d_eq_iff]
    constructor
    · rintro ⟨h1, ⟨h3, h4⟩, h5⟩; exact ⟨⟨h1, fun j hj => h4 j (by omega)⟩, ⟨h3, h4⟩, h5⟩
    · rintro ⟨⟨h1, _⟩, ⟨h3, h4⟩, h5⟩; exact ⟨h1, ⟨h3, h4⟩, h5⟩
  have e3 : entropy e.Q (fun w => (w.2, e.l51g m w)) = entropy e.Q (e.l51U m) := by
    apply l51_entropy_congr_fiber
    intro w z
    simp only [l51U, l51g, Prod.mk.injEq, l51c_eq_iff, l51d_eq_iff]
    constructor
    · rintro ⟨h2, ⟨h3, _⟩, h5⟩; exact ⟨h3, h2, h5⟩
    · rintro ⟨h3, h2, h5⟩; exact ⟨h2, ⟨h3, fun j _ => by rw [h2]⟩, h5⟩
  rw [e1, e2, e3] at h
  linarith

theorem l51_ssa_chain (m : ℕ) :
    entropy e.Q (e.l51U m) + ∑ k ∈ Finset.range m, entropy e.Q (e.l51g k) ≤
      entropy e.Q (e.l51U 0) + ∑ k ∈ Finset.range m, entropy e.Q (e.l51f k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := e.l51_ssa_step m
    linarith

theorem l51_U0 : entropy e.Q (e.l51U 0) = entropy e.Q (e.l51g 0) := by
  apply l51_entropy_congr_fiber
  intro w z
  simp only [l51U, l51g, Prod.mk.injEq, l51c_eq_iff, l51d_eq_iff]
  constructor
  · rintro ⟨_, h2, h5⟩; exact ⟨⟨fun j hj => absurd hj (by omega), fun j _ => by rw [h2]⟩, h5⟩
  · rintro ⟨⟨_, h4⟩, h5⟩; exact ⟨fun j hj => absurd hj (by omega), funext fun j => h4 j (by omega), h5⟩

theorem l51_Un : entropy e.Q (e.l51U n) = entropy e.Q id := by
  apply l51_entropy_congr_fiber
  intro w z
  simp only [l51U, Prod.mk.injEq, l51d_eq_iff, id]
  constructor
  · rintro ⟨h1, h2, _⟩; exact Prod.ext (funext fun j => h1 j j.isLt) h2
  · rintro rfl; exact ⟨fun _ _ => rfl, rfl, rfl⟩

theorem l51_Ppi_pos (i : Fin n) (z0 : Inputs X Y n) (hz0 : z0 ∈ e.Q.support) :
    0 < (e.l51Ppi hn (e.l51om i z0)).toReal := by
  classical
  obtain ⟨hNpos, -⟩ := e.l51_node_value i z0 hz0
    (fun w => l51c (i.val + 1) w = l51c (i.val + 1) z0) (fun w => l51c i.val w = l51c i.val z0)
    (fun w => (l51_aliceView_iff i w z0).symm) (fun w => (l51_bobView_iff i w z0).symm)
    e.augmented [] e.l51Sub_root (List.nil_prefix)
  have hNv : (e.l51nodeRun ⟨i, pre z0 i⟩ (suf z0 i) (z0.1 i) (z0.2 i) (e.l51w0 i z0)).toReal =
      ((e.simulateNode i (pre z0 i) (suf z0 i) e.augmented []).run (z0.1 i) (z0.2 i)
        ((e.augmented.run z0.1 z0.2).1, e.outputA z0 i, e.outputB z0 i)).toReal := rfl
  rw [l51_Ppi_point, l51_simPub_point, l51_sK_point _ _ _ hz0, hNv]
  have pos : ∀ E : Inputs X Y n → Prop, E z0 → 0 < prob e.Q E :=
    fun E hE => (prob_pos_iff _ _).2 ⟨z0, hz0, hE⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := e.l51_mu_pos i z0 hz0
  have := pos (fun w => pre w i = pre z0 i) rfl
  have := pos (fun w => w.1 i = z0.1 i ∧ pre w i = pre z0 i ∧ suf w i = suf z0 i) ⟨rfl, rfl, rfl⟩
  have := pos (fun w => w.1 i = z0.1 i ∧ pre w i = pre z0 i) ⟨rfl, rfl⟩
  positivity

theorem l51_q_pos (i : Fin n) (z0 : Inputs X Y n) (hz0 : z0 ∈ e.Q.support) :
    0 < (e.q hn (e.l51om i z0)).toReal := by
  rw [l51_q_point]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := (prob_pos_iff e.Q (fun w => e.l51om i w = e.l51om i z0)).2 ⟨z0, hz0, rfl⟩
  positivity

theorem l51_sum_q (G : Record X Y A B e.Auxiliary → ℝ) :
    ∑ ω, (e.q hn ω).toReal * G ω =
      (1 / n) * ∑ z, (e.Q z).toReal * ∑ i : Fin n, G (e.l51om i z) := by
  rw [l51_q_eq, l51_sum_bind]
  simp_rw [l51_unif_toReal, l51_sum_map, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]

theorem l51_ac : ∀ ω, e.l51Ppi hn ω = 0 → e.q hn ω = 0 := by
  intro ω hω
  by_contra hq
  have hm : ω ∈ (e.q hn).support := hq
  rw [l51_q_eq] at hm
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
  obtain ⟨i, -, z, hz, rfl⟩ := hm
  have := e.l51_Ppi_pos hn i z hz
  rw [hω] at this; simp at this

theorem l51_expect_logP (hW : 0 < prob e.P (e.winsSet e.selected)) :
    ∑ z, (e.Q z).toReal * Real.logb 2 (e.P z).toReal =
      -entropy e.Q id + Real.logb 2 (prob e.P (e.winsSet e.selected)) := by
  classical
  rw [entropy_id, neg_neg, ← mul_one (Real.logb 2 (prob e.P (e.winsSet e.selected)))]
  have h1 : ∑ z, (e.Q z).toReal = 1 := by
    have := prob_true e.Q
    rw [prob_def] at this; simpa using this
  rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases (ENNReal.toReal_nonneg (a := e.Q z)).eq_or_lt with h | h
  · rw [← h]; ring
  · have hz : z ∈ e.Q.support := (mem_support_iff_toReal_pos _ _).2 h
    have hWz := ((mem_support_condition _ _ hW z).1 hz)
    have hQ : (e.Q z).toReal = (e.P z).toReal / prob e.P (e.winsSet e.selected) := by
      unfold Q; rw [condition_apply_toReal _ _ hW, if_pos hWz.2]
    have hP : 0 < (e.P z).toReal := (mem_support_iff_toReal_pos _ _).1 hWz.1
    have : (e.P z).toReal = (e.Q z).toReal * prob e.P (e.winsSet e.selected) := by
      rw [hQ]; field_simp
    rw [this, Real.logb_mul h.ne' hW.ne']
    ring

theorem l51_divSum_le (hW : 0 < prob e.P (e.winsSet e.selected))
    (hloc : ∀ i, localOutputs (e.coordinate i)) :
    divSum (e.q hn) (e.l51Ppi hn) ≤
      (1 / n) * Real.logb 2 (1 / prob e.P (e.winsSet e.selected)) := by
  unfold divSum
  rw [l51_sum_q]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hz : ∀ z, (e.Q z).toReal *
      ∑ i : Fin n, Real.logb 2 ((e.q hn (e.l51om i z)).toReal / (e.l51Ppi hn (e.l51om i z)).toReal) =
      (e.Q z).toReal * (∑ k ∈ Finset.range n, e.l51F z k - Real.logb 2 (e.P z).toReal -
        ∑ k ∈ Finset.range n, e.l51G z k + e.l51G z 0) := by
    intro z
    rcases (ENNReal.toReal_nonneg (a := e.Q z)).eq_or_lt with h | h
    · rw [← h]; ring
    · have hz : z ∈ e.Q.support := (mem_support_iff_toReal_pos _ _).2 h
      rw [← e.l51_sum_diff hn z hz hloc]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Real.logb_div (e.l51_q_pos hn i z hz).ne' (e.l51_Ppi_pos hn i z hz).ne'
  rw [Finset.sum_congr rfl (fun z _ => hz z)]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hF : ∑ z, (e.Q z).toReal * ∑ k ∈ Finset.range n, e.l51F z k =
      ∑ k ∈ Finset.range n, -entropy e.Q (e.l51f k) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => l51_expect_log_fiber e.Q (e.l51f k)
  have hG : ∑ z, (e.Q z).toReal * ∑ k ∈ Finset.range n, e.l51G z k =
      ∑ k ∈ Finset.range n, -entropy e.Q (e.l51g k) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => l51_expect_log_fiber e.Q (e.l51g k)
  have hG0 : ∑ z, (e.Q z).toReal * e.l51G z 0 = -entropy e.Q (e.l51g 0) :=
    l51_expect_log_fiber e.Q (e.l51g 0)
  rw [hF, hG, hG0, e.l51_expect_logP hW]
  simp only [Finset.sum_neg_distrib]
  have hc := e.l51_ssa_chain n
  rw [e.l51_Un, e.l51_U0] at hc
  rw [one_div, Real.logb_inv]
  linarith

theorem l51_tv_le (R p ε : ℝ) (hsetup : e.Setup R p ε) :
    tv (e.q hn) (e.l51Ppi hn) ≤ delta n p := by
  have hloc := ct_lemma_4_2 hn e R p ε hsetup
  obtain ⟨_, hp, _, _, _, _, _, _, hpS, _⟩ := hsetup
  have hW : 0 < prob e.P (e.winsSet e.selected) := lt_of_lt_of_le hp hpS
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := e.l51_divSum_le hn hW hloc
  have hle : Real.logb 2 (1 / prob e.P (e.winsSet e.selected)) ≤ Real.logb 2 (1 / p) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (one_div_le_one_div_of_le hp hpS)
  have hdiv : divergence (e.q hn) (e.l51Ppi hn) ≤ ((1 / n * Real.logb 2 (1 / p) : ℝ) : EReal) := by
    rw [divergence_eq_divSum _ _ (e.l51_ac hn), EReal.coe_le_coe_iff]
    calc divSum (e.q hn) (e.l51Ppi hn) ≤ (1 / n) * Real.logb 2 (1 / prob e.P (e.winsSet e.selected)) := hd
      _ ≤ 1 / n * Real.logb 2 (1 / p) := mul_le_mul_of_nonneg_left hle (by positivity)
  have := pinsker _ _ _ hdiv
  refine this.trans (le_of_eq ?_)
  unfold delta
  congr 1
  field_simp

end Extraction
end CommThresholdPR.StrongConverse

-- ===== inlined module L51 =====

/-! # CT.L51 — milestone `lemma_5_1` (local name `ct_lemma_5_1`) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem solution {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n)
    (R p ε : ℝ) (hsetup : e.Setup R p ε) (hδ : delta n p ≤ 1 / 2) :
    protocolError e.g e.μ (e.simulation hn) ≤ lawError e.g (e.q hn) + delta n p ∧
    (e.simulation hn).info e.μ ≤ infoSum (e.q hn) +
      2 * logInput X Y * delta n p + 4 * WildeQIT.binaryEntropy (delta n p) := by
  classical
  have htv : tv (e.q hn) (e.l51Ppi hn) ≤ delta n p := e.l51_tv_le hn R p ε hsetup
  have hlaw := e.l51_law_eq hn
  constructor
  · unfold protocolError lawError
    rw [hlaw, prob_map]
    have h := abs_prob_sub_le_tv (e.l51Ppi hn) (e.q hn)
      (fun z => ¬ e.g.accepts z.x z.y z.a z.b)
    rw [tv_comm] at h
    have h' := (abs_le.1 (h.trans htv)).2
    simp only [Extraction.l51Psi] at h' ⊢
    linarith
  · rw [info_eq_infoSum, hlaw]
    have hI : infoSum ((e.l51Ppi hn).map (e.l51Psi hn)) = infoSum (e.l51Ppi hn) := by
      unfold infoSum
      rw [cmi_map, cmi_map]
      have hsupp := e.l51_gam_psi hn
      congr 1
      · exact cmi_congr_ae _ _ _ _ _ _ _ id id (e.l51psi hn) (e.l51gam hn) id id
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun ω hω => (hsupp ω hω).symm)
          (fun _ _ => rfl) (fun _ _ => rfl)
      · exact cmi_congr_ae _ _ _ _ _ _ _ id id (e.l51psi hn) (e.l51gam hn) id id
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun ω hω => (hsupp ω hω).symm)
          (fun _ _ => rfl) (fun _ _ => rfl)
    rw [hI]
    let ρ : Record X Y A B e.Auxiliary → X × Y × e.Auxiliary := fun z => (z.x, z.y, z.v)
    have htv' : tv ((e.l51Ppi hn).map ρ) ((e.q hn).map ρ) ≤ delta n p := by
      refine (tv_map_le _ _ ρ).trans ?_
      rw [tv_comm]; exact htv
    have h := fact_2_4.2 ((e.l51Ppi hn).map ρ) ((e.q hn).map ρ) (delta n p) htv' hδ
    simp only [cmi_map] at h
    have h' := (abs_le.1 h).2
    unfold infoSum
    linarith

