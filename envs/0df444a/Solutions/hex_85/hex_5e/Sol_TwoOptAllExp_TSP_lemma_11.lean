-- Prove2me | solution 1 for TwoOptAllExp.TSP.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:23.633574+00:00
-- url     : https://prove2.me/submissions/31f4682a-8771-42e1-a835-d255a90f2240

import Mathlib
import Theorems.hex_95.hex_fd.Thm_TwoOptAllExp_TSP_tour_structure
import Theorems.hex_0c.hex_4e.Thm_TwoOptAllExp_TSP_tourOf_isTour
import Theorems.hex_8e.hex_18.Thm_TwoOptAllExp_TSP_statesOf_tourOf
import Theorems.hex_91.hex_7e.Thm_TwoOptAllExp_TSP_tau0_eq
import Definitions.hex_70.hex_7c.Def_TwoOptAllExp_TSP_OA_Basic
import Definitions.hex_21.hex_01.Def_TwoOptAllExp_TSP_States

namespace TwoOptAllExp.TSP

open Pt

/-! ## Parts of `stateEdges` -/

inductive swFPart
  | f0 | up (i : ℕ) | lo (i : ℕ) | fn
  deriving DecidableEq

def swFP (n : ℕ) (s : Var → ℕ) : swFPart → List (Sym2 Pt)
  | .f0 => pairsF0 s
  | .up i => pairsUpper s i
  | .lo i => pairsLower s i
  | .fn => [s(C n, endX s n), s(C n, endY s n)]

def swFParts (n : ℕ) : Finset swFPart :=
  {swFPart.f0, swFPart.fn} ∪ (Finset.Icc 1 (n - 1)).image swFPart.up ∪
    (Finset.Icc 1 (n - 1)).image swFPart.lo

def swFKU : Finset Kind := {Kind.A, Kind.A1, Kind.D, Kind.C1}
def swFKL : Finset Kind := {Kind.B, Kind.B1, Kind.E, Kind.C, Kind.D1}
def swFK2 : Finset Kind := {Kind.A2, Kind.B2, Kind.C2, Kind.D2}

def swFsig (n : ℕ) : swFPart → Sym2 Pt → Prop
  | .f0, e => ∀ p ∈ e, p.2 = 0 ∧ p.1 ∉ swFK2
  | .up i, e => 1 ≤ i ∧ i < n ∧ (∀ p ∈ e, p.1 ∈ swFKU ∧ p.2 ≤ i) ∧ ∃ p ∈ e, p.2 = i
  | .lo i, e => 1 ≤ i ∧ i < n ∧ (∀ p ∈ e, p.1 ∈ swFKL ∧ p.2 ≤ i) ∧ ∃ p ∈ e, p.2 = i
  | .fn, e => (∀ p ∈ e, p.1 ∉ swFK2) ∧ ∃ p ∈ e, p.2 = n

def swFsigFix (e : Sym2 Pt) : Prop := ∃ p ∈ e, p.1 ∈ swFK2

theorem swF_mem_parts {n : ℕ} {X : swFPart} :
    X ∈ swFParts n ↔ X = .f0 ∨ X = .fn ∨ (∃ i, 1 ≤ i ∧ i < n ∧ X = .up i) ∨
      (∃ i, 1 ≤ i ∧ i < n ∧ X = .lo i) := by
  cases X <;> simp [swFParts] <;> omega

theorem swF_KUL (k : Kind) (h1 : k ∈ swFKU) (h2 : k ∈ swFKL) : False := by
  cases k <;> simp [swFKU, swFKL] at h1 h2
theorem swF_KU2 (k : Kind) (h1 : k ∈ swFKU) (h2 : k ∈ swFK2) : False := by
  cases k <;> simp [swFKU, swFK2] at h1 h2
theorem swF_KL2 (k : Kind) (h1 : k ∈ swFKL) (h2 : k ∈ swFK2) : False := by
  cases k <;> simp [swFKL, swFK2] at h1 h2

theorem swF_sig_unique {n : ℕ} (hn : 1 ≤ n) {X Y : swFPart} {e : Sym2 Pt}
    (hX : swFsig n X e) (hY : swFsig n Y e) : X = Y := by
  cases X <;> cases Y <;> simp only [swFsig] at hX hY
  all_goals first
    | rfl
    | skip
  · obtain ⟨_, _, _, p, hp, hpi⟩ := hY; have := (hX p hp).1; omega
  · obtain ⟨_, _, _, p, hp, hpi⟩ := hY; have := (hX p hp).1; omega
  · obtain ⟨_, p, hp, hpi⟩ := hY; have := (hX p hp).1; omega
  · obtain ⟨_, _, _, p, hp, hpi⟩ := hX; have := (hY p hp).1; omega
  · obtain ⟨_, _, h1, p, hp, hpi⟩ := hX; obtain ⟨_, _, h2, q, hq, hqi⟩ := hY
    have := (h1 q hq).2; have := (h2 p hp).2; congr 1; omega
  · obtain ⟨_, _, h1, p, hp, hpi⟩ := hX; obtain ⟨_, _, h2, q, hq, hqi⟩ := hY
    exact (swF_KUL _ (h1 p hp).1 (h2 p hp).1).elim
  · obtain ⟨_, h2, h1, p, hp, hpi⟩ := hX; obtain ⟨_, q, hq, hqi⟩ := hY
    have := (h1 q hq).2; omega
  · obtain ⟨_, _, _, p, hp, hpi⟩ := hX; have := (hY p hp).1; omega
  · obtain ⟨_, _, h1, p, hp, hpi⟩ := hX; obtain ⟨_, _, h2, q, hq, hqi⟩ := hY
    exact (swF_KUL _ (h2 p hp).1 (h1 p hp).1).elim
  · obtain ⟨_, _, h1, p, hp, hpi⟩ := hX; obtain ⟨_, _, h2, q, hq, hqi⟩ := hY
    have := (h1 q hq).2; have := (h2 p hp).2; congr 1; omega
  · obtain ⟨_, h2, h1, p, hp, hpi⟩ := hX; obtain ⟨_, q, hq, hqi⟩ := hY
    have := (h1 q hq).2; omega
  · obtain ⟨_, p, hp, hpi⟩ := hX; have := (hY p hp).1; omega
  · obtain ⟨_, p, hp, hpi⟩ := hX; obtain ⟨_, h2, h1, q, hq, hqi⟩ := hY
    have := (h1 p hp).2; omega
  · obtain ⟨_, p, hp, hpi⟩ := hX; obtain ⟨_, h2, h1, q, hq, hqi⟩ := hY
    have := (h1 p hp).2; omega

theorem swF_sig_fix {n : ℕ} {X : swFPart} {e : Sym2 Pt} (hX : swFsig n X e) (hF : swFsigFix e) :
    False := by
  obtain ⟨p, hp, hk⟩ := hF
  cases X <;> simp only [swFsig] at hX
  · exact (hX p hp).2 hk
  · exact swF_KU2 _ (hX.2.2.1 p hp).1 hk
  · exact swF_KL2 _ (hX.2.2.1 p hp).1 hk
  · exact hX.1 p hp hk

theorem swF_sig_P (n : ℕ) (_hn : 1 ≤ n) (s : Var → ℕ) {X : swFPart} (hX : X ∈ swFParts n) :
    ∀ e ∈ swFP n s X, swFsig n X e := by
  rcases swF_mem_parts.1 hX with rfl | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩
  · simp only [swFP, pairsF0, endA, endB]
    split_ifs <;> simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, swFsig, Sym2.mem_iff, forall_eq_or_imp, forall_eq] <;> decide
  · simp only [swFP, endX, endY]
    split_ifs <;> simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, swFsig, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq] <;> simp [swFK2]
  · simp only [swFP, pairsUpper, endX, endA]
    split <;> split_ifs <;> simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, swFsig, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq] <;> simp [swFKU] <;> omega
  · simp only [swFP, pairsLower, endY, endB]
    split <;> split_ifs <;> simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, swFsig, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq] <;> simp [swFKL] <;> omega

theorem swF_sig_fixed (n : ℕ) : ∀ e ∈ fixedEdges n, swFsigFix e := by
  intro e he
  simp only [fixedEdges, List.mem_append, List.mem_flatMap] at he
  rcases he with ⟨i, _, he⟩ | ⟨i, _, he⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [swFsigFix, swFK2]

theorem swF_mem_stateEdges (n : ℕ) (s : Var → ℕ) (e : Sym2 Pt) :
    e ∈ stateEdges n s ↔ e ∈ fixedEdges n ∨ ∃ X ∈ swFParts n, e ∈ swFP n s X := by
  simp only [stateEdges, List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_range'_1,
    swF_mem_parts]
  constructor
  · rintro (((h | h) | ⟨i, hi, h | h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨.f0, Or.inl rfl, h⟩
    · exact Or.inr ⟨.up i, Or.inr (Or.inr (Or.inl ⟨i, hi.1, by omega, rfl⟩)), h⟩
    · exact Or.inr ⟨.lo i, Or.inr (Or.inr (Or.inr ⟨i, hi.1, by omega, rfl⟩)), h⟩
    · exact Or.inr ⟨.fn, Or.inr (Or.inl rfl), h⟩
  · rintro (h | ⟨X, hX, h⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases hX with rfl | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨i, ⟨h1, by omega⟩, Or.inl h⟩)
      · exact Or.inl (Or.inr ⟨i, ⟨h1, by omega⟩, Or.inr h⟩)

/-- The difference of two state edge sets is the union of the part differences. -/
theorem swF_sdiff_eq (n : ℕ) (hn : 1 ≤ n) (s t : Var → ℕ) :
    stateEdges n s \ stateEdges n t =
      (swFParts n).biUnion (fun X => (swFP n s X).toFinset \ (swFP n t X).toFinset) := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    rw [swF_mem_stateEdges] at h1 h2
    rcases h1 with h | ⟨X, hX, h⟩
    · exact (h2 (Or.inl h)).elim
    · exact ⟨X, hX, h, fun h' => h2 (Or.inr ⟨X, hX, h'⟩)⟩
  · rintro ⟨X, hX, h1, h2⟩
    refine ⟨(swF_mem_stateEdges n s e).2 (Or.inr ⟨X, hX, h1⟩), fun h => ?_⟩
    have hsX := swF_sig_P n hn s hX e h1
    rcases (swF_mem_stateEdges n t e).1 h with h | ⟨Y, hY, h⟩
    · exact swF_sig_fix hsX (swF_sig_fixed n e h)
    · have := swF_sig_unique hn hsX (swF_sig_P n hn t hY e h)
      subst this; exact h2 h

theorem swF_card_sdiff (n : ℕ) (hn : 1 ≤ n) (s t : Var → ℕ) :
    (stateEdges n s \ stateEdges n t).card =
      ∑ X ∈ swFParts n, ((swFP n s X).toFinset \ (swFP n t X).toFinset).card := by
  rw [swF_sdiff_eq n hn, Finset.card_biUnion]
  intro X hX Y hY hXY
  rw [Function.onFun, Finset.disjoint_left]
  intro e h1 h2
  simp only [Finset.mem_sdiff, List.mem_toFinset] at h1 h2
  exact hXY (swF_sig_unique hn (swF_sig_P n hn s hX e h1.1) (swF_sig_P n hn s hY e h2.1))

/-! ## Templates for the parts -/

inductive swFTU | D | C' | A | A' | X | X'
  deriving DecidableEq

def swFφU (i : ℕ) : swFTU → Pt
  | .D => D i | .C' => C' i | .A => A i | .A' => A' i | .X => X i | .X' => X' i

theorem swFφU_inj (i : ℕ) (hi : 1 ≤ i) : Function.Injective (swFφU i) := by
  intro a b h
  cases a <;> cases b <;> simp [swFφU, Prod.ext_iff] at h ⊢ <;> omega

def swFpU (d a0 a1 : ℕ) : List (Sym2 swFTU) :=
  let ex : swFTU := if a0 = 0 then .X else .X'
  let ea : swFTU := if a1 = 0 then .A else .A'
  match d with
  | 0 => [s(.D, .C'), s(ex, ea)]
  | 1 => [s(.D, ea), s(.C', ex)]
  | _ => [s(.D, ex), s(.C', ea)]

theorem swF_pairsUpper_eq (s : Var → ℕ) (i : ℕ) :
    pairsUpper s i = (swFpU (s (.D i)) (s (.A (i - 1))) (s (.A i))).map (Sym2.map (swFφU i)) := by
  unfold pairsUpper swFpU endX endA
  generalize s (.D i) = d
  rcases d with _ | _ | d <;> split_ifs <;> simp [swFφU]

inductive swFTL | E | C | D' | B | B' | Y | Y'
  deriving DecidableEq

def swFφL (i : ℕ) : swFTL → Pt
  | .E => E i | .C => C i | .D' => D' i | .B => B i | .B' => B' i | .Y => Y i | .Y' => Y' i

theorem swFφL_inj (i : ℕ) (hi : 1 ≤ i) : Function.Injective (swFφL i) := by
  intro a b h
  cases a <;> cases b <;> simp [swFφL, Prod.ext_iff] at h ⊢ <;> omega

def swFpL (e b0 b1 : ℕ) : List (Sym2 swFTL) :=
  let ey : swFTL := if b0 = 0 then .Y else .Y'
  let eb : swFTL := if b1 = 0 then .B else .B'
  match e with
  | 0 => [s(.E, .D'), s(.E, eb), s(.C, ey)]
  | 1 => [s(.E, .C), s(.E, eb), s(.D', ey)]
  | 2 => [s(.E, .C), s(.E, .D'), s(ey, eb)]
  | 3 => [s(.E, .C), s(.E, ey), s(.D', eb)]
  | _ => [s(.E, .D'), s(.E, ey), s(.C, eb)]

theorem swF_pairsLower_eq (s : Var → ℕ) (i : ℕ) :
    pairsLower s i = (swFpL (s (.E i)) (s (.B (i - 1))) (s (.B i))).map (Sym2.map (swFφL i)) := by
  unfold pairsLower swFpL endY endB
  generalize s (.E i) = e
  rcases e with _ | _ | _ | _ | _ | e <;> split_ifs <;> simp [swFφL]

inductive swFT0 | C | C' | A | A' | B | B'
  deriving DecidableEq

def swFφ0 : swFT0 → Pt
  | .C => C 0 | .C' => C' 0 | .A => A 0 | .A' => A' 0 | .B => B 0 | .B' => B' 0

theorem swFφ0_inj : Function.Injective swFφ0 := by
  intro a b h
  cases a <;> cases b <;> simp [swFφ0, Prod.ext_iff] at h ⊢

def swFp0 (c a b : ℕ) : List (Sym2 swFT0) :=
  let ea : swFT0 := if a = 0 then .A else .A'
  let eb : swFT0 := if b = 0 then .B else .B'
  if c = 0 then [s(.C, ea), s(.C', eb)] else [s(.C, eb), s(.C', ea)]

theorem swF_pairsF0_eq (s : Var → ℕ) :
    pairsF0 s = (swFp0 (s .C0) (s (.A 0)) (s (.B 0))).map (Sym2.map swFφ0) := by
  unfold pairsF0 swFp0 endA endB
  split_ifs <;> simp [swFφ0]

inductive swFTN | C | X | X' | Y | Y'
  deriving DecidableEq

def swFφN (n : ℕ) : swFTN → Pt
  | .C => C n | .X => X n | .X' => X' n | .Y => Y n | .Y' => Y' n

theorem swFφN_inj (n : ℕ) (hn : 1 ≤ n) : Function.Injective (swFφN n) := by
  intro a b h
  cases a <;> cases b <;> simp [swFφN, Prod.ext_iff] at h ⊢ <;> omega

def swFpN (a b : ℕ) : List (Sym2 swFTN) :=
  [s(.C, if a = 0 then .X else .X'), s(.C, if b = 0 then .Y else .Y')]

theorem swF_pairsFn_eq (n : ℕ) (s : Var → ℕ) :
    [s(C n, endX s n), s(C n, endY s n)] =
      (swFpN (s (.A (n - 1))) (s (.B (n - 1)))).map (Sym2.map (swFφN n)) := by
  unfold swFpN endX endY
  split_ifs <;> simp [swFφN]

theorem swF_card_map {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (l₁ l₂ : List (Sym2 α)) :
    ((l₁.map (Sym2.map f)).toFinset \ (l₂.map (Sym2.map f)).toFinset).card =
      (l₁.toFinset \ l₂.toFinset).card := by
  have h : ∀ l : List (Sym2 α), (l.map (Sym2.map f)).toFinset = l.toFinset.image (Sym2.map f) := by
    intro l; ext x; simp
  rw [h, h, ← Finset.image_sdiff _ _ (Sym2.map.injective hf),
    Finset.card_image_of_injective _ (Sym2.map.injective hf)]

def swFdU (d a0 a1 d' a0' a1' : ℕ) : ℕ :=
  ((swFpU d a0 a1).toFinset \ (swFpU d' a0' a1').toFinset).card
def swFdL (e b0 b1 e' b0' b1' : ℕ) : ℕ :=
  ((swFpL e b0 b1).toFinset \ (swFpL e' b0' b1').toFinset).card
def swFd0 (c a b c' a' b' : ℕ) : ℕ :=
  ((swFp0 c a b).toFinset \ (swFp0 c' a' b').toFinset).card
def swFdN (a b a' b' : ℕ) : ℕ :=
  ((swFpN a b).toFinset \ (swFpN a' b').toFinset).card

def swFchkU (d a0 a1 d' a0' a1' : ℕ) : Prop :=
  ((d ≠ d' ∨ a0 ≠ a0' ∨ a1 ≠ a1') → 1 ≤ swFdU d a0 a1 d' a0' a1') ∧
  (d ≠ d' → 2 ≤ swFdU d a0 a1 d' a0' a1') ∧ swFdU d a0 a1 d' a0' a1' ≤ 2 ∧
  (d = d' → a0 = a0' → swFdU d a0 a1 d' a0' a1' ≤ 1) ∧
  (d = d' → a1 = a1' → swFdU d a0 a1 d' a0' a1' ≤ 1)
instance (d a0 a1 d' a0' a1' : ℕ) : Decidable (swFchkU d a0 a1 d' a0' a1') := by
  unfold swFchkU; infer_instance
theorem swFchkU_all : ∀ d < 3, ∀ a0 < 2, ∀ a1 < 2, ∀ d' < 3, ∀ a0' < 2, ∀ a1' < 2,
    swFchkU d a0 a1 d' a0' a1' := by decide

def swFexc (e e' : ℕ) : Prop := (e, e') ∈ ([(0, 3), (3, 0), (1, 4), (4, 1)] : List (ℕ × ℕ))
instance (e e' : ℕ) : Decidable (swFexc e e') := by unfold swFexc; infer_instance

def swFchkL (e b0 b1 e' b0' b1' : ℕ) : Prop :=
  ((e ≠ e' ∨ b0 ≠ b0' ∨ b1 ≠ b1') → 1 ≤ swFdL e b0 b1 e' b0' b1') ∧
  (e ≠ e' → 2 ≤ swFdL e b0 b1 e' b0' b1') ∧
  (swFexc e e' → 3 ≤ swFdL e b0 b1 e' b0' b1') ∧
  (¬ swFexc e e' → b0 = b0' → b1 = b1' → swFdL e b0 b1 e' b0' b1' ≤ 2) ∧
  (e = e' → b0 = b0' → swFdL e b0 b1 e' b0' b1' ≤ 1) ∧
  (e = e' → b1 = b1' → swFdL e b0 b1 e' b0' b1' ≤ 1)
instance (e b0 b1 e' b0' b1' : ℕ) : Decidable (swFchkL e b0 b1 e' b0' b1') := by
  unfold swFchkL; infer_instance
theorem swFchkL_all : ∀ e < 5, ∀ b0 < 2, ∀ b1 < 2, ∀ e' < 5, ∀ b0' < 2, ∀ b1' < 2,
    swFchkL e b0 b1 e' b0' b1' := by decide

def swFchk0 (c a b c' a' b' : ℕ) : Prop :=
  ((c ≠ c' ∨ a ≠ a' ∨ b ≠ b') → 1 ≤ swFd0 c a b c' a' b') ∧
  (c ≠ c' → 2 ≤ swFd0 c a b c' a' b') ∧ (a ≠ a' → b ≠ b' → 2 ≤ swFd0 c a b c' a' b') ∧
  swFd0 c a b c' a' b' ≤ 2 ∧
  (c = c' → a = a' → swFd0 c a b c' a' b' ≤ 1) ∧ (c = c' → b = b' → swFd0 c a b c' a' b' ≤ 1)
instance (c a b c' a' b' : ℕ) : Decidable (swFchk0 c a b c' a' b') := by
  unfold swFchk0; infer_instance
theorem swFchk0_all : ∀ c < 2, ∀ a < 2, ∀ b < 2, ∀ c' < 2, ∀ a' < 2, ∀ b' < 2,
    swFchk0 c a b c' a' b' := by decide

def swFchkN (a b a' b' : ℕ) : Prop :=
  ((a ≠ a' ∨ b ≠ b') → 1 ≤ swFdN a b a' b') ∧ (a ≠ a' → b ≠ b' → 2 ≤ swFdN a b a' b') ∧
  (a = a' → swFdN a b a' b' ≤ 1) ∧ (b = b' → swFdN a b a' b' ≤ 1)
instance (a b a' b' : ℕ) : Decidable (swFchkN a b a' b') := by
  unfold swFchkN; infer_instance
theorem swFchkN_all : ∀ a < 2, ∀ b < 2, ∀ a' < 2, ∀ b' < 2, swFchkN a b a' b' := by decide

/-! ## Part differences in terms of states -/

def swFd (n : ℕ) (s t : Var → ℕ) (X : swFPart) : ℕ :=
  ((swFP n s X).toFinset \ (swFP n t X).toFinset).card

theorem swFd_up (n : ℕ) (s t : Var → ℕ) (i : ℕ) (hi : 1 ≤ i) :
    swFd n s t (.up i) = swFdU (s (.D i)) (s (.A (i - 1))) (s (.A i))
      (t (.D i)) (t (.A (i - 1))) (t (.A i)) := by
  simp only [swFd, swFP, swF_pairsUpper_eq]; exact swF_card_map (swFφU_inj i hi) _ _

theorem swFd_lo (n : ℕ) (s t : Var → ℕ) (i : ℕ) (hi : 1 ≤ i) :
    swFd n s t (.lo i) = swFdL (s (.E i)) (s (.B (i - 1))) (s (.B i))
      (t (.E i)) (t (.B (i - 1))) (t (.B i)) := by
  simp only [swFd, swFP, swF_pairsLower_eq]; exact swF_card_map (swFφL_inj i hi) _ _

theorem swFd_f0 (n : ℕ) (s t : Var → ℕ) :
    swFd n s t .f0 = swFd0 (s .C0) (s (.A 0)) (s (.B 0)) (t .C0) (t (.A 0)) (t (.B 0)) := by
  simp only [swFd, swFP, swF_pairsF0_eq]; exact swF_card_map swFφ0_inj _ _

theorem swFd_fn (n : ℕ) (hn : 1 ≤ n) (s t : Var → ℕ) :
    swFd n s t .fn = swFdN (s (.A (n - 1))) (s (.B (n - 1))) (t (.A (n - 1))) (t (.B (n - 1))) := by
  simp only [swFd, swFP]; rw [swF_pairsFn_eq, swF_pairsFn_eq]
  exact swF_card_map (swFφN_inj n hn) _ _

theorem swF_bnd {n : ℕ} {s : Var → ℕ} (hs : IsAssignment n s) (v : Var) (hv : v.Exists n) :
    s v < v.numValues := (hs v).1 hv

theorem swF_exists_of_ne {n : ℕ} {s t : Var → ℕ} (hs : IsAssignment n s) (ht : IsAssignment n t)
    {v : Var} (h : s v ≠ t v) : v.Exists n := by
  by_contra hc; exact h (((hs v).2 hc).trans ((ht v).2 hc).symm)

theorem swF_chkU (n : ℕ) {s t : Var → ℕ} (hs : IsAssignment n s) (ht : IsAssignment n t) (i : ℕ)
    (h1 : 1 ≤ i) (h2 : i < n) :
    swFchkU (s (.D i)) (s (.A (i - 1))) (s (.A i)) (t (.D i)) (t (.A (i - 1))) (t (.A i)) := by
  have b1 := swF_bnd hs (.D i) ⟨h1, h2⟩; have b2 := swF_bnd hs (.A (i - 1)) (by show i - 1 < n; omega)
  have b3 := swF_bnd hs (.A i) (by show i < n; omega)
  have c1 := swF_bnd ht (.D i) ⟨h1, h2⟩; have c2 := swF_bnd ht (.A (i - 1)) (by show i - 1 < n; omega)
  have c3 := swF_bnd ht (.A i) (by show i < n; omega)
  exact swFchkU_all _ b1 _ b2 _ b3 _ c1 _ c2 _ c3

theorem swF_chkL (n : ℕ) {s t : Var → ℕ} (hs : IsAssignment n s) (ht : IsAssignment n t) (i : ℕ)
    (h1 : 1 ≤ i) (h2 : i < n) :
    swFchkL (s (.E i)) (s (.B (i - 1))) (s (.B i)) (t (.E i)) (t (.B (i - 1))) (t (.B i)) := by
  have b1 := swF_bnd hs (.E i) ⟨h1, h2⟩; have b2 := swF_bnd hs (.B (i - 1)) (by show i - 1 < n; omega)
  have b3 := swF_bnd hs (.B i) (by show i < n; omega)
  have c1 := swF_bnd ht (.E i) ⟨h1, h2⟩; have c2 := swF_bnd ht (.B (i - 1)) (by show i - 1 < n; omega)
  have c3 := swF_bnd ht (.B i) (by show i < n; omega)
  exact swFchkL_all _ b1 _ b2 _ b3 _ c1 _ c2 _ c3

theorem swF_chk0 (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) :
    swFchk0 (s .C0) (s (.A 0)) (s (.B 0)) (t .C0) (t (.A 0)) (t (.B 0)) := by
  have b1 := swF_bnd hs .C0 trivial; have b2 := swF_bnd hs (.A 0) (by show 0 < n; omega)
  have b3 := swF_bnd hs (.B 0) (by show 0 < n; omega)
  have c1 := swF_bnd ht .C0 trivial; have c2 := swF_bnd ht (.A 0) (by show 0 < n; omega)
  have c3 := swF_bnd ht (.B 0) (by show 0 < n; omega)
  exact swFchk0_all _ b1 _ b2 _ b3 _ c1 _ c2 _ c3

theorem swF_chkN (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) :
    swFchkN (s (.A (n - 1))) (s (.B (n - 1))) (t (.A (n - 1))) (t (.B (n - 1))) := by
  have b2 := swF_bnd hs (.A (n - 1)) (by show n - 1 < n; omega)
  have b3 := swF_bnd hs (.B (n - 1)) (by show n - 1 < n; omega)
  have c2 := swF_bnd ht (.A (n - 1)) (by show n - 1 < n; omega)
  have c3 := swF_bnd ht (.B (n - 1)) (by show n - 1 < n; omega)
  exact swFchkN_all _ b2 _ b3 _ c2 _ c3

/-! ## Dependencies of parts -/

def swFdep (n : ℕ) : swFPart → List Var
  | .f0 => [.A 0, .B 0, .C0]
  | .up i => [.A (i - 1), .A i, .D i]
  | .lo i => [.B (i - 1), .B i, .E i]
  | .fn => [.A (n - 1), .B (n - 1)]

theorem swFd_zero (n : ℕ) (hn : 1 ≤ n) (s t : Var → ℕ) (X : swFPart) (hX : X ∈ swFParts n)
    (h : ∀ w ∈ swFdep n X, s w = t w) : swFd n s t X = 0 := by
  rcases swF_mem_parts.1 hX with rfl | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩ <;>
    simp only [swFdep, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
  · rw [swFd_f0, swFd0, h.1, h.2.1, h.2.2]; simp
  · rw [swFd_fn n hn, swFdN, h.1, h.2]; simp
  · rw [swFd_up n s t i h1, swFdU, h.1, h.2.1, h.2.2]; simp
  · rw [swFd_lo n s t i h1, swFdL, h.1, h.2.1, h.2.2]; simp

/-- Any differing dependency costs at least one edge. -/
theorem swFd_pos (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) (X : swFPart) (hX : X ∈ swFParts n) (v : Var) (hv : v ∈ swFdep n X)
    (hne : s v ≠ t v) : 1 ≤ swFd n s t X := by
  rcases swF_mem_parts.1 hX with rfl | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩ <;>
    simp only [swFdep, List.mem_cons, List.not_mem_nil, or_false] at hv
  · rw [swFd_f0]; apply (swF_chk0 n hn hs ht).1
    rcases hv with rfl | rfl | rfl <;> simp_all
  · rw [swFd_fn n hn]; apply (swF_chkN n hn hs ht).1
    rcases hv with rfl | rfl <;> simp_all
  · rw [swFd_up n s t i h1]; apply (swF_chkU n hs ht i h1 h2).1
    rcases hv with rfl | rfl | rfl <;> simp_all
  · rw [swFd_lo n s t i h1]; apply (swF_chkL n hs ht i h1 h2).1
    rcases hv with rfl | rfl | rfl <;> simp_all

/-! ## Parts affected by a state -/

def swFpartsOf (n : ℕ) : Var → Finset swFPart
  | .A i => {if i = 0 then .f0 else .up i, if i + 1 = n then .fn else .up (i + 1)}
  | .B i => {if i = 0 then .f0 else .lo i, if i + 1 = n then .fn else .lo (i + 1)}
  | .C0 => {.f0}
  | .D i => {.up i}
  | .E i => {.lo i}

theorem swF_partsOf_spec (n : ℕ) (hn : 1 ≤ n) (v : Var) (hv : v.Exists n) (X : swFPart) :
    X ∈ swFpartsOf n v ↔ X ∈ swFParts n ∧ v ∈ swFdep n X := by
  rw [swF_mem_parts]
  cases v <;> simp only [Var.Exists] at hv <;> cases X <;>
    simp [swFpartsOf, swFdep] <;> (try split_ifs) <;> (try simp) <;>
    first | omega | (constructor <;> intro <;> omega)

theorem swF_card_partsOf (n : ℕ) (v : Var) : (swFpartsOf n v).card ≤ 2 := by
  cases v <;> simp only [swFpartsOf] <;>
    first | exact Finset.card_le_two | simp

/-! ## Single change: at most two edges (unless an exception) -/

def swFLA (i : ℕ) : swFPart := if i = 0 then .f0 else .up i
def swFRA (n i : ℕ) : swFPart := if i + 1 = n then .fn else .up (i + 1)
def swFLB (i : ℕ) : swFPart := if i = 0 then .f0 else .lo i
def swFRB (n i : ℕ) : swFPart := if i + 1 = n then .fn else .lo (i + 1)

theorem swF_partsOf_A (n i : ℕ) : swFpartsOf n (.A i) = {swFLA i, swFRA n i} := rfl
theorem swF_partsOf_B (n i : ℕ) : swFpartsOf n (.B i) = {swFLB i, swFRB n i} := rfl

def swFcost : Var → ℕ
  | .A _ | .B _ => 1
  | _ => 2

theorem swFd_single_le (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) (v : Var) (hvE : v.Exists n) (hw : ∀ w, w ≠ v → s w = t w)
    (hexc : ¬ ∃ i, v = .E i ∧ swFexc (s v) (t v)) (X : swFPart) (hX : X ∈ swFpartsOf n v) :
    swFd n s t X ≤ swFcost v := by
  cases v with
  | A i =>
    simp only [Var.Exists] at hvE
    simp only [swF_partsOf_A, Finset.mem_insert, Finset.mem_singleton, swFLA, swFRA] at hX
    simp only [swFcost]
    rcases hX with h | h <;> split_ifs at h with hi <;> subst h
    · rw [swFd_f0]; subst hi
      exact (swF_chk0 n hn hs ht).2.2.2.2.2 (hw .C0 (by simp)) (hw (.B 0) (by simp))
    · rw [swFd_up n s t i (by omega)]
      exact (swF_chkU n hs ht i (by omega) hvE).2.2.2.1 (hw (.D i) (by simp))
        (hw (.A (i - 1)) (by simp; omega))
    · rw [swFd_fn n hn]
      exact (swF_chkN n hn hs ht).2.2.2 (hw (.B (n - 1)) (by simp))
    · rw [swFd_up n s t (i + 1) (by omega)]
      exact (swF_chkU n hs ht (i + 1) (by omega) (by omega)).2.2.2.2 (hw (.D (i + 1)) (by simp))
        (hw (.A (i + 1)) (by simp))
  | B i =>
    simp only [Var.Exists] at hvE
    simp only [swF_partsOf_B, Finset.mem_insert, Finset.mem_singleton, swFLB, swFRB] at hX
    simp only [swFcost]
    rcases hX with h | h <;> split_ifs at h with hi <;> subst h
    · rw [swFd_f0]; subst hi
      exact (swF_chk0 n hn hs ht).2.2.2.2.1 (hw .C0 (by simp)) (hw (.A 0) (by simp))
    · rw [swFd_lo n s t i (by omega)]
      exact (swF_chkL n hs ht i (by omega) hvE).2.2.2.2.1 (hw (.E i) (by simp))
        (hw (.B (i - 1)) (by simp; omega))
    · rw [swFd_fn n hn]
      exact (swF_chkN n hn hs ht).2.2.1 (hw (.A (n - 1)) (by simp))
    · rw [swFd_lo n s t (i + 1) (by omega)]
      exact (swF_chkL n hs ht (i + 1) (by omega) (by omega)).2.2.2.2.2 (hw (.E (i + 1)) (by simp))
        (hw (.B (i + 1)) (by simp))
  | C0 =>
    simp only [swFpartsOf, Finset.mem_singleton] at hX; subst hX
    rw [swFd_f0]; exact (swF_chk0 n hn hs ht).2.2.2.1
  | D i =>
    simp only [swFpartsOf, Finset.mem_singleton] at hX; subst hX
    simp only [Var.Exists] at hvE
    rw [swFd_up n s t i hvE.1]; exact (swF_chkU n hs ht i hvE.1 hvE.2).2.2.1
  | E i =>
    simp only [swFpartsOf, Finset.mem_singleton] at hX; subst hX
    simp only [Var.Exists] at hvE
    rw [swFd_lo n s t i hvE.1]
    refine (swF_chkL n hs ht i hvE.1 hvE.2).2.2.2.1 (fun h => hexc ⟨i, rfl, h⟩) ?_ ?_
    · exact hw (.B (i - 1)) (by simp)
    · exact hw (.B i) (by simp)

theorem swF_single (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) (v : Var) (hv : s v ≠ t v) (hw : ∀ w, w ≠ v → s w = t w)
    (hexc : ¬ ∃ i, v = .E i ∧ swFexc (s v) (t v)) :
    ∑ X ∈ swFParts n, swFd n s t X ≤ 2 := by
  have hvE := swF_exists_of_ne hs ht hv
  calc ∑ X ∈ swFParts n, swFd n s t X ≤ ∑ X ∈ swFpartsOf n v, swFd n s t X := by
        apply Finset.sum_le_sum_of_ne_zero
        intro X hX hne
        rw [swF_partsOf_spec n hn v hvE]
        refine ⟨hX, ?_⟩
        by_contra hvX
        exact hne (swFd_zero n hn s t X hX (fun w hw' => hw w (fun h => hvX (h ▸ hw'))))
    _ ≤ ∑ X ∈ swFpartsOf n v, swFcost v :=
        Finset.sum_le_sum (fun X hX => swFd_single_le n hn hs ht v hvE hw hexc X hX)
    _ = (swFpartsOf n v).card * swFcost v := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 := by
        cases v <;> simp only [swFcost, swFpartsOf, Finset.card_singleton, mul_one] <;>
          first | omega | exact Finset.card_le_two

/-! ## Two changes: at least three edges -/

theorem swF_pos' (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) {v : Var} (hv : s v ≠ t v) {X : swFPart} (hX : X ∈ swFpartsOf n v) :
    X ∈ swFParts n ∧ 1 ≤ swFd n s t X := by
  have hE := swF_exists_of_ne hs ht hv
  obtain ⟨h1, h2⟩ := (swF_partsOf_spec n hn v hE X).1 hX
  exact ⟨h1, swFd_pos n hn hs ht X h1 v h2 hv⟩

theorem swF_three (n : ℕ) (s t : Var → ℕ) {X Y Z : swFPart} (hX : X ∈ swFParts n)
    (hY : Y ∈ swFParts n) (hZ : Z ∈ swFParts n) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (dX : 1 ≤ swFd n s t X) (dY : 1 ≤ swFd n s t Y) (dZ : 1 ≤ swFd n s t Z) :
    3 ≤ ∑ X ∈ swFParts n, swFd n s t X := by
  have hsub : ({X, Y, Z} : Finset swFPart) ⊆ swFParts n := by
    intro W hW; simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl | rfl <;> assumption
  have := Finset.sum_le_sum_of_subset (f := swFd n s t) hsub
  rw [Finset.sum_insert (by simp [hXY, hXZ]), Finset.sum_insert (by simp [hYZ]),
    Finset.sum_singleton] at this
  omega

theorem swF_two (n : ℕ) (s t : Var → ℕ) {X Y : swFPart} (hX : X ∈ swFParts n)
    (hY : Y ∈ swFParts n) (hXY : X ≠ Y) (dX : 2 ≤ swFd n s t X) (dY : 1 ≤ swFd n s t Y) :
    3 ≤ ∑ X ∈ swFParts n, swFd n s t X := by
  have hsub : ({X, Y} : Finset swFPart) ⊆ swFParts n := by
    intro W hW; simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl <;> assumption
  have := Finset.sum_le_sum_of_subset (f := swFd n s t) hsub
  rw [Finset.sum_insert (by simp [hXY]), Finset.sum_singleton] at this
  omega

theorem swF_ge2 (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) (v : Var) (hv : s v ≠ t v) (hk : ∀ i, v ≠ .A i ∧ v ≠ .B i)
    (X : swFPart) (hX : X ∈ swFpartsOf n v) : 2 ≤ swFd n s t X := by
  have hE := swF_exists_of_ne hs ht hv
  cases v with
  | A i => exact absurd rfl (hk i).1
  | B i => exact absurd rfl (hk i).2
  | C0 =>
    simp only [swFpartsOf, Finset.mem_singleton] at hX; subst hX
    rw [swFd_f0]; exact (swF_chk0 n hn hs ht).2.1 hv
  | D i =>
    simp only [swFpartsOf, Finset.mem_singleton] at hX; subst hX
    simp only [Var.Exists] at hE
    rw [swFd_up n s t i hE.1]; exact (swF_chkU n hs ht i hE.1 hE.2).2.1 hv
  | E i =>
    simp only [swFpartsOf, Finset.mem_singleton] at hX; subst hX
    simp only [Var.Exists] at hE
    rw [swFd_lo n s t i hE.1]; exact (swF_chkL n hs ht i hE.1 hE.2).2.1 hv

theorem swF_one_part (v : Var) (hk : ∀ i, v ≠ .A i ∧ v ≠ .B i) (n : ℕ) :
    ∃ X, swFpartsOf n v = {X} := by
  cases v with
  | A i => exact absurd rfl (hk i).1
  | B i => exact absurd rfl (hk i).2
  | C0 => exact ⟨_, rfl⟩
  | D i => exact ⟨_, rfl⟩
  | E i => exact ⟨_, rfl⟩

theorem swF_one_inj (n : ℕ) (v w : Var) (hk : ∀ i, v ≠ .A i ∧ v ≠ .B i)
    (hk' : ∀ i, w ≠ .A i ∧ w ≠ .B i) (X : swFPart) (hv : swFpartsOf n v = {X})
    (hw : swFpartsOf n w = {X}) : v = w := by
  cases v <;> cases w <;>
    first
    | exact ((hk _).1 rfl).elim
    | exact ((hk _).2 rfl).elim
    | exact ((hk' _).1 rfl).elim
    | exact ((hk' _).2 rfl).elim
    | (simp only [swFpartsOf, Finset.singleton_inj] at hv hw; subst hv; simp_all)

theorem swF_LA_ne_RA (n i : ℕ) : swFLA i ≠ swFRA n i := by
  simp only [swFLA, swFRA]; split_ifs <;> simp

theorem swF_LB_ne_RB (n i : ℕ) : swFLB i ≠ swFRB n i := by
  simp only [swFLB, swFRB]; split_ifs <;> simp

theorem swF_onepart_ge (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) (v w : Var) (hvw : v ≠ w) (hv : s v ≠ t v) (hw : s w ≠ t w)
    (hk : ∀ i, v ≠ .A i ∧ v ≠ .B i) : 3 ≤ ∑ X ∈ swFParts n, swFd n s t X := by
  obtain ⟨X, hX⟩ := swF_one_part v hk n
  have hXm : X ∈ swFpartsOf n v := by rw [hX]; simp
  have h2 := swF_ge2 n hn hs ht v hv hk X hXm
  have hXp := (swF_pos' n hn hs ht hv hXm).1
  obtain ⟨Y, hYm, hYX⟩ : ∃ Y ∈ swFpartsOf n w, Y ≠ X := by
    by_cases hkw : ∀ i, w ≠ .A i ∧ w ≠ .B i
    · obtain ⟨Y, hY⟩ := swF_one_part w hkw n
      refine ⟨Y, by rw [hY]; simp, fun h => hvw ?_⟩
      subst h
      exact swF_one_inj n v w hk hkw _ hX hY
    · cases w with
      | A j =>
        by_cases h : swFLA j = X
        · exact ⟨swFRA n j, by simp [swF_partsOf_A], fun h' => swF_LA_ne_RA n j (h.trans h'.symm)⟩
        · exact ⟨swFLA j, by simp [swF_partsOf_A], h⟩
      | B j =>
        by_cases h : swFLB j = X
        · exact ⟨swFRB n j, by simp [swF_partsOf_B], fun h' => swF_LB_ne_RB n j (h.trans h'.symm)⟩
        · exact ⟨swFLB j, by simp [swF_partsOf_B], h⟩
      | C0 => exact (hkw (fun i => by simp)).elim
      | D j => exact (hkw (fun i => by simp)).elim
      | E j => exact (hkw (fun i => by simp)).elim
  obtain ⟨hYp, hY1⟩ := swF_pos' n hn hs ht hw hYm
  exact swF_two n s t hXp hYp (Ne.symm hYX) h2 hY1

theorem swF_AA (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) (i j : ℕ) (hij : i < j) (hv : s (.A i) ≠ t (.A i))
    (hw : s (.A j) ≠ t (.A j)) : 3 ≤ ∑ X ∈ swFParts n, swFd n s t X := by
  obtain ⟨h1, d1⟩ := swF_pos' n hn hs ht hv (X := swFLA i) (by simp [swF_partsOf_A])
  obtain ⟨h2, d2⟩ := swF_pos' n hn hs ht hv (X := swFRA n i) (by simp [swF_partsOf_A])
  obtain ⟨h3, d3⟩ := swF_pos' n hn hs ht hw (X := swFRA n j) (by simp [swF_partsOf_A])
  refine swF_three n s t h1 h2 h3 (swF_LA_ne_RA n i) ?_ ?_ d1 d2 d3
  · simp only [swFLA, swFRA]; split_ifs <;> simp <;> omega
  · simp only [swFRA]; split_ifs <;> simp <;> omega

theorem swF_BB (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) (i j : ℕ) (hij : i < j) (hv : s (.B i) ≠ t (.B i))
    (hw : s (.B j) ≠ t (.B j)) : 3 ≤ ∑ X ∈ swFParts n, swFd n s t X := by
  obtain ⟨h1, d1⟩ := swF_pos' n hn hs ht hv (X := swFLB i) (by simp [swF_partsOf_B])
  obtain ⟨h2, d2⟩ := swF_pos' n hn hs ht hv (X := swFRB n i) (by simp [swF_partsOf_B])
  obtain ⟨h3, d3⟩ := swF_pos' n hn hs ht hw (X := swFRB n j) (by simp [swF_partsOf_B])
  refine swF_three n s t h1 h2 h3 (swF_LB_ne_RB n i) ?_ ?_ d1 d2 d3
  · simp only [swFLB, swFRB]; split_ifs <;> simp <;> omega
  · simp only [swFRB]; split_ifs <;> simp <;> omega

theorem swF_AB (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) (i j : ℕ) (hv : s (.A i) ≠ t (.A i))
    (hw : s (.B j) ≠ t (.B j)) : 3 ≤ ∑ X ∈ swFParts n, swFd n s t X := by
  have hiE : i < n := swF_exists_of_ne hs ht hv
  have hjE : j < n := swF_exists_of_ne hs ht hw
  obtain ⟨h1, d1⟩ := swF_pos' n hn hs ht hv (X := swFLA i) (by simp [swF_partsOf_A])
  obtain ⟨h2, d2⟩ := swF_pos' n hn hs ht hv (X := swFRA n i) (by simp [swF_partsOf_A])
  by_cases hj : j = 0
  · subst hj
    by_cases hn1 : n = 1
    · subst hn1
      have hi : i = 0 := by omega
      subst hi
      have hf0 : 2 ≤ swFd 1 s t .f0 := by rw [swFd_f0]; exact (swF_chk0 1 hn hs ht).2.2.1 hv hw
      refine swF_two 1 s t (X := .f0) (Y := .fn) (by simp [swF_mem_parts]) (by simp [swF_mem_parts])
        (by simp) hf0 ?_
      exact (swF_pos' 1 hn hs ht hv (X := .fn) (by simp [swF_partsOf_A, swFRA])).2
    · obtain ⟨h3, d3⟩ := swF_pos' n hn hs ht hw (X := swFRB n 0) (by simp [swF_partsOf_B])
      refine swF_three n s t h1 h2 h3 (swF_LA_ne_RA n i) ?_ ?_ d1 d2 d3
      · simp only [swFLA, swFRB]; split_ifs <;> simp <;> omega
      · simp only [swFRA, swFRB]; split_ifs <;> simp <;> omega
  · obtain ⟨h3, d3⟩ := swF_pos' n hn hs ht hw (X := swFLB j) (by simp [swF_partsOf_B])
    refine swF_three n s t h1 h2 h3 (swF_LA_ne_RA n i) ?_ ?_ d1 d2 d3
    · simp only [swFLA, swFLB]; split_ifs <;> simp <;> omega
    · simp only [swFRA, swFLB]; split_ifs <;> simp <;> omega

theorem swF_two_ge (n : ℕ) (hn : 1 ≤ n) {s t : Var → ℕ} (hs : IsAssignment n s)
    (ht : IsAssignment n t) (v w : Var) (hvw : v ≠ w) (hv : s v ≠ t v) (hw : s w ≠ t w) :
    3 ≤ ∑ X ∈ swFParts n, swFd n s t X := by
  by_cases hk : ∀ i, v ≠ .A i ∧ v ≠ .B i
  · exact swF_onepart_ge n hn hs ht v w hvw hv hw hk
  by_cases hk' : ∀ i, w ≠ .A i ∧ w ≠ .B i
  · exact swF_onepart_ge n hn hs ht w v (Ne.symm hvw) hw hv hk'
  push Not at hk hk'
  obtain ⟨i, hi⟩ := hk; obtain ⟨j, hj⟩ := hk'
  by_cases hA : v = .A i <;> by_cases hA' : w = .A j
  · subst hA hA'
    have : i ≠ j := fun h => hvw (by rw [h])
    rcases Nat.lt_or_gt_of_ne this with h | h
    · exact swF_AA n hn hs ht i j h hv hw
    · exact swF_AA n hn hs ht j i h hw hv
  · have hB' : w = .B j := by simpa [hA'] using hj
    subst hA hB'; exact swF_AB n hn hs ht i j hv hw
  · have hB : v = .B i := by simpa [hA] using hi
    subst hB hA'; exact swF_AB n hn hs ht j i hw hv
  · have hB : v = .B i := by simpa [hA] using hi
    have hB' : w = .B j := by simpa [hA'] using hj
    subst hB hB'
    have : i ≠ j := fun h => hvw (by rw [h])
    rcases Nat.lt_or_gt_of_ne this with h | h
    · exact swF_BB n hn hs ht i j h hv hw
    · exact swF_BB n hn hs ht j i h hw hv

/-! ## Assembly -/

theorem swF_raw_sdiff {n : ℕ} (A B : Finset (Sym2 (Vtx n))) : raw (A \ B) = raw A \ raw B := by
  unfold raw; exact Finset.image_sdiff _ _ (Sym2.map.injective Subtype.val_injective)

theorem swF_card_tour (n : ℕ) (hn : 1 ≤ n) (s t : Var → ℕ) :
    (tourOf n s \ tourOf n t).card = ∑ X ∈ swFParts n, swFd n s t X := by
  rw [← card_raw, swF_raw_sdiff, raw_tourOf n hn s, raw_tourOf n hn t]
  exact swF_card_sdiff n hn s t

theorem lemma_11_proof (n : ℕ) (hn : 1 ≤ n) :
    (∀ s : Var → ℕ, IsAssignment n s → (IsTourOf (G n) (tourOf n s) ↔ ValidStates n s)) ∧
    (∀ τ σ : Finset (Sym2 (Vtx n)), IsTourOf (G n) τ → IsTourOf (G n) σ → τ ≠ σ →
      IsKSwap 2 τ σ → ∃! v : Var, statesOf n τ v ≠ statesOf n σ v) ∧
    (∀ (s t : Var → ℕ) (v : Var), IsAssignment n s → IsAssignment n t →
      ValidStates n s → ValidStates n t → s v ≠ t v → (∀ w, w ≠ v → s w = t w) →
        (IsKSwap 2 (tourOf n s) (tourOf n t) ↔
          ¬ ∃ i, v = .E i ∧
            (s v, t v) ∈ ([(0, 3), (3, 0), (1, 4), (4, 1)] : List (ℕ × ℕ)))) := by
  refine ⟨fun s hs => ⟨fun h => ?_, fun h => tourOf_isTour n hn s hs h⟩, ?_, ?_⟩
  · have := tour_structure n hn _ h
    rw [statesOf_tourOf n hn s hs] at this
    exact this.2.1
  · intro τ σ hτ hσ hne hk
    obtain ⟨hsA, -, hsT⟩ := tour_structure n hn τ hτ
    obtain ⟨htA, -, htT⟩ := tour_structure n hn σ hσ
    have hcard : τ.card = σ.card := by rw [hτ.card_eq, hσ.card_eq]
    have h2 : (tourOf n (statesOf n τ) \ tourOf n (statesOf n σ)).card ≤ 2 := by
      rw [hsT, htT]; exact (isKSwap_two_iff hcard).1 hk
    rw [swF_card_tour n hn] at h2
    by_cases hall : ∀ v, statesOf n τ v = statesOf n σ v
    · exact absurd (hsT.symm.trans ((congrArg (tourOf n) (funext hall)).trans htT)) hne
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      refine ⟨v, hv, fun w hw => ?_⟩
      by_contra hwv
      have := swF_two_ge n hn hsA htA w v hwv hw hv
      omega
  · intro s t v hs ht hvs hvt hne hw
    have hτ := tourOf_isTour n hn s hs hvs
    have hσ := tourOf_isTour n hn t ht hvt
    have hcard : (tourOf n s).card = (tourOf n t).card := by rw [hτ.card_eq, hσ.card_eq]
    rw [isKSwap_two_iff hcard, swF_card_tour n hn]
    constructor
    · rintro hle ⟨i, rfl, hex⟩
      have hE := swF_exists_of_ne hs ht hne
      simp only [Var.Exists] at hE
      have hmem : swFPart.lo i ∈ swFParts n := by
        rw [swF_mem_parts]; exact Or.inr (Or.inr (Or.inr ⟨i, hE.1, hE.2, rfl⟩))
      have h3 : 3 ≤ swFd n s t (.lo i) := by
        rw [swFd_lo n s t i hE.1]
        exact (swF_chkL n hs ht i hE.1 hE.2).2.2.1 hex
      have := Finset.single_le_sum (f := swFd n s t) (fun _ _ => Nat.zero_le _) hmem
      omega
    · intro hexc
      exact swF_single n hn hs ht v hne hw hexc

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ s : Var → ℕ, IsAssignment n s → (IsTourOf (G n) (tourOf n s) ↔ ValidStates n s)) ∧
    (∀ τ σ : Finset (Sym2 (Vtx n)), IsTourOf (G n) τ → IsTourOf (G n) σ → τ ≠ σ →
      IsKSwap 2 τ σ → ∃! v : Var, statesOf n τ v ≠ statesOf n σ v) ∧
    (∀ (s t : Var → ℕ) (v : Var), IsAssignment n s → IsAssignment n t →
      ValidStates n s → ValidStates n t → s v ≠ t v → (∀ w, w ≠ v → s w = t w) →
        (IsKSwap 2 (tourOf n s) (tourOf n t) ↔
          ¬ ∃ i, v = .E i ∧
            (s v, t v) ∈ ([(0, 3), (3, 0), (1, 4), (4, 1)] : List (ℕ × ℕ)))) := by
  apply TwoOptAllExp.TSP.lemma_11_proof <;> assumption
