-- Prove2me | solution 1 for ErrAmpOV.fact_2_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:44:18.386569+00:00
-- url     : https://prove2.me/submissions/a7271d2e-f8c5-4acf-a879-f3a5cd6d9c3f

import Mathlib
import Definitions.hex_38.hex_4c.Def_ErrAmpOV_OV
import Definitions.hex_9b.hex_9b.Def_ErrAmpOV_kOV
import Definitions.hex_ad.hex_cf.Def_ErrAmpOV_SizeDecides

set_option autoImplicit false

namespace ErrAmpOV.F26Lib

def V {ι : Type} (x : ι → Bool) (gs : List (Gate ι)) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) []

variable {ι : Type} (x : ι → Bool)

lemma V_append (gs : List (Gate ι)) (g : Gate ι) :
    V x (gs ++ [g]) = V x gs ++ [g.eval x (V x gs)] := by
  simp [V, List.foldl_append]

lemma V_length (gs : List (Gate ι)) : (V x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [V_append, ih]

/-- `w` reads value `b` after gate list `P`, whatever gates follow. -/
def Good (P : List (Gate ι)) (w : Wire ι) (b : Bool) : Prop :=
  ∀ Q, w.read x (V x (P ++ Q)) = b

lemma good_inp (P : List (Gate ι)) (i : ι) : Good x P (.inp i) (x i) := fun _ => rfl

lemma good_ext {P : List (Gate ι)} {w : Wire ι} {b : Bool} (h : Good x P w b) (R : List (Gate ι)) :
    Good x (P ++ R) w b := by
  intro Q; rw [List.append_assoc]; exact h _

lemma good_new (P : List (Gate ι)) (g : Gate ι) :
    Good x (P ++ [g]) (.gate P.length) (g.eval x (V x P)) := by
  intro Q
  have hp : ∀ (l1 l2 : List (Gate ι)), ∃ t, V x (l1 ++ l2) = V x l1 ++ t := by
    intro l1 l2
    induction l2 using List.reverseRecOn with
    | nil => exact ⟨[], by simp⟩
    | append_singleton l2 g ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t ++ [g.eval x (V x (l1 ++ l2))], ?_⟩
      rw [← List.append_assoc, V_append, ht]; simp [ht]
  obtain ⟨t, ht⟩ := hp (P ++ [g]) Q
  simp only [Wire.read]
  rw [ht, V_append, List.append_assoc, List.getD_append_right _ _ _ _ (by rw [V_length])]
  simp [V_length]

/-- Boolean formulas. -/
inductive Fm (ι : Type) : Type where
  | lit (i : ι)
  | const (b : Bool)
  | not (f : Fm ι)
  | and (f g : Fm ι)
  | or (f g : Fm ι)

def Fm.ev : Fm ι → Bool
  | .lit i => x i
  | .const b => b
  | .not f => !(f.ev)
  | .and f g => f.ev && g.ev
  | .or f g => f.ev || g.ev

def Fm.sz : Fm ι → ℕ
  | .lit _ => 0
  | .const _ => 1
  | .not f => f.sz + 1
  | .and f g => f.sz + g.sz + 1
  | .or f g => f.sz + g.sz + 1

def comp (P : List (Gate ι)) : Fm ι → List (Gate ι) × Wire ι
  | .lit i => (P, .inp i)
  | .const b => (P ++ [.const b], .gate P.length)
  | .not f => let r := comp P f; (r.1 ++ [.not r.2], .gate r.1.length)
  | .and f g => let r1 := comp P f; let r2 := comp r1.1 g;
      (r2.1 ++ [.and r1.2 r2.2], .gate r2.1.length)
  | .or f g => let r1 := comp P f; let r2 := comp r1.1 g;
      (r2.1 ++ [.or r1.2 r2.2], .gate r2.1.length)

lemma comp_spec (f : Fm ι) : ∀ P : List (Gate ι),
    (∃ R, (comp P f).1 = P ++ R ∧ R.length = f.sz) ∧ Good x (comp P f).1 (comp P f).2 (f.ev x) := by
  induction f with
  | lit i => intro P; exact ⟨⟨[], by simp [comp, Fm.sz]⟩, good_inp x P i⟩
  | const b =>
    intro P
    refine ⟨⟨[.const b], by simp [comp, Fm.sz]⟩, ?_⟩
    have := good_new x P (.const b); simpa [comp, Fm.ev, Gate.eval] using this
  | not f ih =>
    intro P
    obtain ⟨⟨R, hR, hl⟩, hg⟩ := ih P
    refine ⟨⟨R ++ [.not (comp P f).2], by simp [comp, hR], by simp [hl, Fm.sz]⟩, ?_⟩
    have := good_new x (comp P f).1 (.not (comp P f).2)
    simp only [comp, Fm.ev]
    convert this using 1
    simp only [Gate.eval]
    have h0 := hg []; rw [List.append_nil] at h0; rw [h0]
  | and f g ihf ihg =>
    intro P
    obtain ⟨⟨R1, hR1, hl1⟩, hg1⟩ := ihf P
    obtain ⟨⟨R2, hR2, hl2⟩, hg2⟩ := ihg (comp P f).1
    refine ⟨⟨R1 ++ R2 ++ [.and (comp P f).2 (comp (comp P f).1 g).2], ?_,
      by simp [hl1, hl2, Fm.sz]; omega⟩, ?_⟩
    · show (comp (comp P f).1 g).1 ++ _ = _
      rw [hR2, hR1]; simp
    have := good_new x (comp (comp P f).1 g).1 (.and (comp P f).2 (comp (comp P f).1 g).2)
    simp only [comp, Fm.ev]
    convert this using 1
    simp only [Gate.eval]
    have h1 := good_ext x hg1 R2 []; rw [List.append_nil, ← hR2] at h1
    have h2 := hg2 []; rw [List.append_nil] at h2
    rw [h1, h2]
  | or f g ihf ihg =>
    intro P
    obtain ⟨⟨R1, hR1, hl1⟩, hg1⟩ := ihf P
    obtain ⟨⟨R2, hR2, hl2⟩, hg2⟩ := ihg (comp P f).1
    refine ⟨⟨R1 ++ R2 ++ [.or (comp P f).2 (comp (comp P f).1 g).2], ?_,
      by simp [hl1, hl2, Fm.sz]; omega⟩, ?_⟩
    · show (comp (comp P f).1 g).1 ++ _ = _
      rw [hR2, hR1]; simp
    have := good_new x (comp (comp P f).1 g).1 (.or (comp P f).2 (comp (comp P f).1 g).2)
    simp only [comp, Fm.ev]
    convert this using 1
    simp only [Gate.eval]
    have h1 := good_ext x hg1 R2 []; rw [List.append_nil, ← hR2] at h1
    have h2 := hg2 []; rw [List.append_nil] at h2
    rw [h1, h2]

/-- The circuit of a formula. -/
def toCirc (f : Fm ι) : Circuit ι := ⟨(comp [] f).1, [(comp [] f).2]⟩

lemma toCirc_eval (f : Fm ι) (x : ι → Bool) : (toCirc f).eval x = [f.ev x] := by
  have h := (comp_spec x f []).2 []
  rw [List.append_nil] at h
  simp only [toCirc, Circuit.eval, List.map_cons, List.map_nil]
  have : Circuit.values ⟨(comp [] f).1, [(comp [] f).2]⟩ x = V x (comp [] f).1 := rfl
  rw [this, h]

lemma toCirc_size (f : Fm ι) : (toCirc f).size = f.sz := by
  obtain ⟨⟨R, hR, hl⟩, _⟩ := comp_spec (fun _ => false) f []
  simp [toCirc, Circuit.size, hR, hl]

def bigOr : List (Fm ι) → Fm ι
  | [] => .const false
  | f :: l => .or f (bigOr l)

def bigAnd : List (Fm ι) → Fm ι
  | [] => .const true
  | f :: l => .and f (bigAnd l)

lemma bigOr_ev (l : List (Fm ι)) : (bigOr l).ev x = l.any (Fm.ev x) := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [bigOr, Fm.ev, ih]

lemma bigAnd_ev (l : List (Fm ι)) : (bigAnd l).ev x = l.all (Fm.ev x) := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [bigAnd, Fm.ev, ih]

lemma bigOr_sz {α : Type} (l : List α) (F : α → Fm ι) (s : ℕ) (h : ∀ a, (F a).sz = s) :
    (bigOr (l.map F)).sz = 1 + l.length * (s + 1) := by
  induction l with
  | nil => simp [bigOr, Fm.sz]
  | cons a l ih => simp [bigOr, Fm.sz, ih, h]; ring

lemma bigAnd_sz {α : Type} (l : List α) (F : α → Fm ι) (s : ℕ) (h : ∀ a, (F a).sz = s) :
    (bigAnd (l.map F)).sz = 1 + l.length * (s + 1) := by
  induction l with
  | nil => simp [bigAnd, Fm.sz]
  | cons a l ih => simp [bigAnd, Fm.sz, ih, h]; ring

noncomputable def kF (k n d : ℕ) : Fm (Fin k × Fin n × Fin d) :=
  bigOr ((Finset.univ : Finset (Fin k → Fin n)).toList.map fun a =>
    bigAnd ((List.finRange d).map fun l =>
      bigOr ((List.finRange k).map fun j => .not (.lit (j, a j, l)))))

lemma kF_ev (k n d : ℕ) (x : Fin k × Fin n × Fin d → Bool) : (kF k n d).ev x = kOV k n d x := by
  unfold kF kOV
  rw [bigOr_ev]
  simp only [List.any_map, Function.comp_def, bigAnd_ev, List.all_map, bigOr_ev, List.any_map,
    Fm.ev]
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true, List.all_eq_true]

lemma kF_sz (k n d : ℕ) : (kF k n d).sz = 1 + n ^ k * (1 + d * (1 + k * 2 + 1) + 1) := by
  unfold kF
  rw [bigOr_sz _ _ (1 + d * (1 + k * 2 + 1))]
  · simp
  · intro a
    rw [bigAnd_sz _ _ (1 + k * 2)]
    · simp
    · intro l
      rw [bigOr_sz _ _ 1]
      · simp
      · intro j; simp [Fm.sz]

theorem kov (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ,
    SizeDecides (C * ((n : ℝ) ^ k * d + 1)) (kOV k n d) := by
  refine ⟨2 * k + 4, by positivity, ?_⟩
  intro n d
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨⟨[.const (kOV k n 0 (fun _ => false))], [.gate 0]⟩, ?_, ?_⟩
    · simp [Circuit.size]; nlinarith
    · intro x
      have : kOV k n 0 x = kOV k n 0 (fun _ => false) := by
        unfold kOV; congr 1; apply propext
        constructor <;> rintro ⟨a, _⟩ <;> exact ⟨a, fun l => l.elim0⟩
      simp [Circuit.eval, Circuit.values, Wire.read, Gate.eval, this]
  · refine ⟨toCirc (kF k n d), ?_, fun x => by rw [toCirc_eval, kF_ev]⟩
    rw [toCirc_size, kF_sz]
    have hn : n ^ k ≤ n ^ k * d := Nat.le_mul_of_pos_right _ hd
    have : 1 + n ^ k * (1 + d * (1 + k * 2 + 1) + 1) ≤ (2 * k + 4) * (n ^ k * d + 1) := by
      nlinarith
    calc ((1 + n ^ k * (1 + d * (1 + k * 2 + 1) + 1) : ℕ) : ℝ)
        ≤ (((2 * k + 4) * (n ^ k * d + 1) : ℕ) : ℝ) := by exact_mod_cast this
      _ = (2 * k + 4) * ((n : ℝ) ^ k * d + 1) := by push_cast; ring

end ErrAmpOV.F26Lib

open ErrAmpOV in
theorem solution :
    (∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ, SizeDecides (C * ((n : ℝ) ^ 2 * d + 1)) (OV n d)) ∧
    (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ, SizeDecides (C * ((n : ℝ) ^ k * d + 1)) (kOV k n d)) := by
  refine ⟨?_, F26Lib.kov⟩
  obtain ⟨C, hC, h⟩ := F26Lib.kov 2
  refine ⟨C, hC, fun n d => ?_⟩
  have heq : OV n d = kOV 2 n d := by
    funext x
    unfold OV kOV
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, j, hij⟩
      refine ⟨![i, j], fun l => ?_⟩
      by_contra hc
      push Not at hc
      have h0 := hc 0; have h1 := hc 1
      simp at h0 h1
      exact hij l ⟨by simpa using h0, by simpa using h1⟩
    · rintro ⟨a, ha⟩
      refine ⟨a 0, a 1, fun l hl => ?_⟩
      obtain ⟨j, hj⟩ := ha l
      fin_cases j
      · simp [hl.1] at hj
      · simp [hl.2] at hj
  rw [heq]; exact h n d
