-- Prove2me | solution 1 for Prove2MeLiang03123.exact_normalization
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T15:57:36.731981+00:00
-- url     : https://prove2.me/submissions/68e5edea-ac9f-4c37-ba5d-75d8177539cf

import Definitions.hex_30.hex_88.Def_Prove2MeLiang03123

open Prove2MeLiang03123

namespace C123

def opts (h : ℕ) : List ℕ :=
  (if h = 1 ∨ h = 2 ∨ h = 4 then [0] else []) ++ (if 1 < h then [h-1] else []) ++
    (if 3 < h then [h-3] else []) ++ (if 4 < h then [h-4] else [])

theorem mem_opts {h h' : ℕ} : h' ∈ opts h ↔ Allowed h h' := by
  unfold opts Allowed
  by_cases h1 : h = 1 ∨ h = 2 ∨ h = 4 <;> by_cases h2 : 1 < h <;> by_cases h3 : 3 < h <;>
    by_cases h4 : 4 < h <;> simp [h1, h2, h3, h4] <;> omega

theorem lt_of_mem_opts {h h' : ℕ} (hm : h' ∈ opts h) : h' < h := by
  rw [mem_opts] at hm; unfold Allowed at hm; omega

theorem opts_big {h : ℕ} (hh : 5 ≤ h) : opts h = [h-1, h-3, h-4] := by
  unfold opts
  have h1 : ¬ (h = 1 ∨ h = 2 ∨ h = 4) := by omega
  simp [h1, show 1 < h by omega, show 3 < h by omega, show 4 < h by omega]

def tbl : List (List ℕ) :=
  [[6901, 6063, 7546, 7546, 3934, 3031, 8062, 8062, 6127, 7546, 7546, 3934, 3031, 8062, 8062, 6127, 7546, 7546, 3934, 3031, 8062, 8062, 6127, 7546, 7546, 3934],
   [3934, 7546, 6127, 6063, 7675, 7546, 5615, 6127, 7546, 6127, 6063, 7933, 6063, 5611, 6063, 8126, 7159, 6063, 7869, 6063, 5611, 6063, 8126, 7159, 6063, 7869],
   [5611, 4063, 6901, 6909, 7869, 6063, 7933, 7933, 4063, 6901, 6909, 8127, 7675, 7159, 4063, 6901, 6063, 7933, 5615, 7546, 7159, 3031, 6901, 6063, 7935, 5611],
   [3934, 7546, 6127, 6063, 7675, 7546, 5615, 6127, 7546, 6127, 6063, 7933, 6063, 5611, 6063, 8126, 7159, 6063, 7869, 6063, 5611, 6063, 8126, 7159, 6063, 7869],
   [6901, 6063, 7546, 7546, 3934, 3031, 8062, 8062, 6127, 7546, 7546, 3934, 3031, 8062, 8062, 6127, 7546, 7546, 3934, 3031, 8062, 8062, 6127, 7546, 7546, 3934],
   [8127, 6901, 4063, 4055, 7159, 7933, 3039, 3067, 6903, 4063, 4055, 7671, 8062, 4063, 7675, 7547, 4063, 3031, 7159, 7933, 4063, 7675, 7547, 4063, 3031, 7159],
   [5611, 4063, 6901, 6909, 7869, 6063, 7933, 7933, 4063, 6901, 6909, 8127, 7675, 7159, 4063, 6901, 6063, 7933, 5615, 7546, 7159, 3031, 6901, 6063, 7935, 5611],
   [8127, 6901, 4063, 4055, 7159, 7933, 3039, 3067, 6903, 4063, 4055, 7671, 8062, 4063, 7675, 7547, 4063, 3031, 7159, 7933, 4063, 7675, 7547, 4063, 3031, 7159],
   [3030, 8126, 7546, 7546, 3934, 3934, 7546, 8062, 8062, 7546, 7546, 3934, 4063, 7546, 8062, 6110, 7546, 7546, 3934, 3031, 8062, 8062, 6127, 7546, 7546, 3934]]

def T (a b m g : ℕ) : Bool := ((tbl.getD (3 * a + b) []).getD m 0).testBit g

def nm (m : ℕ) : ℕ := if m < 19 then m else 19 + (m - 19) % 7
def ng (g : ℕ) : ℕ := if g < 6 then g else 6 + (g - 6) % 7

def out (a b x y : ℕ) : Bool :=
  if x ≤ y then T a b (nm x) (ng (y - x)) else T a b (nm y) (ng (x - y))

def rec (a b x y : ℕ) : Bool :=
  ((opts a).isEmpty && (opts b).isEmpty && (opts x).isEmpty && (opts y).isEmpty) ||
    (opts a).any (fun a' => !out a' b x y) || (opts b).any (fun b' => !out a b' x y) ||
    (opts x).any (fun x' => !out a b x' y) || (opts y).any (fun y' => !out a b x y')

theorem fin_check : ∀ a < 3, ∀ b < 3, ∀ x < 48, ∀ y < 48, rec a b x y = out a b x y := by
  decide +kernel

theorem out_congr (a b : ℕ) {x y x' y' : ℕ}
    (h : (x ≤ y ↔ x' ≤ y') ∧ (x ≤ y → nm x = nm x' ∧ ng (y - x) = ng (y' - x')) ∧
      (¬ x ≤ y → nm y = nm y' ∧ ng (x - y) = ng (x' - y'))) :
    out a b x y = out a b x' y' := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold out
  by_cases hxy : x ≤ y
  · have := h2 hxy
    rw [if_pos hxy, if_pos (h1.mp hxy), this.1, this.2]
  · have := h3 hxy
    rw [if_neg hxy, if_neg (fun h => hxy (h1.mpr h)), this.1, this.2]

theorem any_congr_mem {l : List ℕ} {f g : ℕ → Bool} (h : ∀ z ∈ l, f z = g z) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [List.any_cons]
    rw [h z (by simp), ih (fun w hw => h w (by simp [hw]))]

theorem rec_down {a b x y : ℕ} (hx : 30 ≤ x) (hy : 30 ≤ y) :
    rec a b x y = rec a b (x - 7) (y - 7) := by
  unfold rec
  rw [opts_big (h := x) (by omega), opts_big (h := y) (by omega),
    opts_big (h := x - 7) (by omega), opts_big (h := y - 7) (by omega)]
  have e0 : (fun a' => !out a' b x y) = (fun a' => !out a' b (x - 7) (y - 7)) := by
    funext a'; congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e0' : (fun b' => !out a b' x y) = (fun b' => !out a b' (x - 7) (y - 7)) := by
    funext b'; congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e1 : out a b (x - 1) y = out a b (x - 7 - 1) (y - 7) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e2 : out a b (x - 3) y = out a b (x - 7 - 3) (y - 7) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e3 : out a b (x - 4) y = out a b (x - 7 - 4) (y - 7) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e4 : out a b x (y - 1) = out a b (x - 7) (y - 7 - 1) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e5 : out a b x (y - 3) = out a b (x - 7) (y - 7 - 3) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e6 : out a b x (y - 4) = out a b (x - 7) (y - 7 - 4) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  simp only [List.any_cons, List.any_nil, List.isEmpty_cons, Bool.and_false,
    Bool.false_or, Bool.or_false, e0, e0', e1, e2, e3, e4, e5, e6]

theorem rec_gap_y {a b x y : ℕ} (h : x + 17 ≤ y) :
    rec a b x y = rec a b x (y - 7) := by
  unfold rec
  rw [opts_big (h := y) (by omega), opts_big (h := y - 7) (by omega)]
  have e0 : (fun a' => !out a' b x y) = (fun a' => !out a' b x (y - 7)) := by
    funext a'; congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e0' : (fun b' => !out a b' x y) = (fun b' => !out a b' x (y - 7)) := by
    funext b'; congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e1 : (opts x).any (fun x' => !out a b x' y) =
      (opts x).any (fun x' => !out a b x' (y - 7)) := by
    apply any_congr_mem
    intro z hz
    have := lt_of_mem_opts hz
    congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e4 : out a b x (y - 1) = out a b x (y - 7 - 1) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e5 : out a b x (y - 3) = out a b x (y - 7 - 3) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e6 : out a b x (y - 4) = out a b x (y - 7 - 4) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  simp only [List.any_cons, List.any_nil, List.isEmpty_cons, Bool.and_false,
    Bool.false_or, Bool.or_false, e0, e0', e1, e4, e5, e6]

theorem rec_gap_x {a b x y : ℕ} (h : y + 17 ≤ x) :
    rec a b x y = rec a b (x - 7) y := by
  unfold rec
  rw [opts_big (h := x) (by omega), opts_big (h := x - 7) (by omega)]
  have e0 : (fun a' => !out a' b x y) = (fun a' => !out a' b (x - 7) y) := by
    funext a'; congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e0' : (fun b' => !out a b' x y) = (fun b' => !out a b' (x - 7) y) := by
    funext b'; congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e1 : (opts y).any (fun y' => !out a b x y') =
      (opts y).any (fun y' => !out a b (x - 7) y') := by
    apply any_congr_mem
    intro z hz
    have := lt_of_mem_opts hz
    congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e4 : out a b (x - 1) y = out a b (x - 7 - 1) y := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e5 : out a b (x - 3) y = out a b (x - 7 - 3) y := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e6 : out a b (x - 4) y = out a b (x - 7 - 4) y := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  simp only [List.any_cons, List.any_nil, List.isEmpty_cons, Bool.and_false,
    Bool.false_or, Bool.or_false, e0, e0', e1, e4, e5, e6]

theorem rec_eq : ∀ n a b x y, a < 3 → b < 3 → x + y ≤ n → rec a b x y = out a b x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b x y ha hb hn
    by_cases hfin : x < 48 ∧ y < 48
    · exact fin_check a ha b hb x hfin.1 y hfin.2
    by_cases hbig : 30 ≤ x ∧ 30 ≤ y
    · rw [rec_down hbig.1 hbig.2, ih (x + y - 14) (by omega) a b (x - 7) (y - 7) ha hb (by omega)]
      (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
    by_cases hy : x + 17 ≤ y
    · rw [rec_gap_y hy, ih (x + y - 7) (by omega) a b x (y - 7) ha hb (by omega)]
      (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
    · have hx : y + 17 ≤ x := by omega
      rw [rec_gap_x hx, ih (x + y - 7) (by omega) a b (x - 7) y ha hb (by omega)]
      (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))

theorem rec_eq' {a b x y : ℕ} (ha : a < 3) (hb : b < 3) : rec a b x y = out a b x y :=
  rec_eq _ a b x y ha hb le_rfl

theorem step_iff {a b x y : ℕ} {Q : List ℕ} :
    Step [a, b, x, y] Q ↔ (∃ z ∈ opts a, Q = [z, b, x, y]) ∨ (∃ z ∈ opts b, Q = [a, z, x, y]) ∨
      (∃ z ∈ opts x, Q = [a, b, z, y]) ∨ (∃ z ∈ opts y, Q = [a, b, x, z]) := by
  constructor
  · rintro ⟨l, r, h, h', hP, hQ, hA⟩
    rw [← mem_opts] at hA
    rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨s, _ | ⟨t, l⟩⟩⟩⟩
    · simp at hP; obtain ⟨rfl, rfl⟩ := hP; subst hQ; exact Or.inl ⟨h', hA, rfl⟩
    · simp at hP; obtain ⟨rfl, rfl, rfl⟩ := hP; subst hQ; exact Or.inr (Or.inl ⟨h', hA, rfl⟩)
    · simp at hP; obtain ⟨rfl, rfl, rfl, rfl⟩ := hP; subst hQ
      exact Or.inr (Or.inr (Or.inl ⟨h', hA, rfl⟩))
    · simp at hP; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hP; subst hQ
      exact Or.inr (Or.inr (Or.inr ⟨h', hA, rfl⟩))
    · simp at hP
  · rintro (⟨z, hm, rfl⟩ | ⟨z, hm, rfl⟩ | ⟨z, hm, rfl⟩ | ⟨z, hm, rfl⟩) <;> rw [mem_opts] at hm
    · exact ⟨[], [b, x, y], a, z, rfl, rfl, hm⟩
    · exact ⟨[a], [x, y], b, z, rfl, rfl, hm⟩
    · exact ⟨[a, b], [y], x, z, rfl, rfl, hm⟩
    · exact ⟨[a, b, x], [], y, z, rfl, rfl, hm⟩

theorem wins_iff : ∀ f a b x y, a < 3 → b < 3 → a + b + x + y ≤ f →
    (winsUpTo f [a, b, x, y] ↔ out a b x y = true) := by
  intro f
  induction f with
  | zero =>
    intro a b x y ha hb hs
    have : a = 0 ∧ b = 0 ∧ x = 0 ∧ y = 0 := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    simp [winsUpTo]; decide
  | succ f ih =>
    intro a b x y ha hb hs
    rw [← rec_eq' ha hb]
    simp only [winsUpTo]
    unfold rec
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true]
    have hno : (¬ ∃ Q, Step [a, b, x, y] Q) ↔
        ((opts a = [] ∧ opts b = []) ∧ opts x = []) ∧ opts y = [] := by
      simp only [step_iff, List.eq_nil_iff_forall_not_mem]
      constructor
      · intro h
        exact ⟨⟨⟨fun z hz => h ⟨_, Or.inl ⟨z, hz, rfl⟩⟩,
          fun z hz => h ⟨_, Or.inr (Or.inl ⟨z, hz, rfl⟩)⟩⟩,
          fun z hz => h ⟨_, Or.inr (Or.inr (Or.inl ⟨z, hz, rfl⟩))⟩⟩,
          fun z hz => h ⟨_, Or.inr (Or.inr (Or.inr ⟨z, hz, rfl⟩))⟩⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ⟨Q, (⟨z, hz, -⟩ | ⟨z, hz, -⟩ | ⟨z, hz, -⟩ | ⟨z, hz, -⟩)⟩
        exacts [h1 z hz, h2 z hz, h3 z hz, h4 z hz]
    rw [hno]
    have hex : (∃ Q, Step [a, b, x, y] Q ∧ ¬ winsUpTo f Q) ↔
        (((∃ z ∈ opts a, out z b x y = false) ∨ (∃ z ∈ opts b, out a z x y = false)) ∨
          (∃ z ∈ opts x, out a b z y = false)) ∨ ∃ z ∈ opts y, out a b x z = false := by
      simp only [step_iff]
      constructor
      · rintro ⟨Q, (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩), hw⟩
        · have := lt_of_mem_opts hz
          rw [ih z b x y (by omega) hb (by omega)] at hw
          exact Or.inl (Or.inl (Or.inl ⟨z, hz, by simpa using hw⟩))
        · have := lt_of_mem_opts hz
          rw [ih a z x y ha (by omega) (by omega)] at hw
          exact Or.inl (Or.inl (Or.inr ⟨z, hz, by simpa using hw⟩))
        · have := lt_of_mem_opts hz
          rw [ih a b z y ha hb (by omega)] at hw
          exact Or.inl (Or.inr ⟨z, hz, by simpa using hw⟩)
        · have := lt_of_mem_opts hz
          rw [ih a b x z ha hb (by omega)] at hw
          exact Or.inr ⟨z, hz, by simpa using hw⟩
      · rintro (((⟨z, hz, hw⟩ | ⟨z, hz, hw⟩) | ⟨z, hz, hw⟩) | ⟨z, hz, hw⟩)
        · have := lt_of_mem_opts hz
          exact ⟨_, Or.inl ⟨z, hz, rfl⟩, by rw [ih z b x y (by omega) hb (by omega)]; simp [hw]⟩
        · have := lt_of_mem_opts hz
          exact ⟨_, Or.inr (Or.inl ⟨z, hz, rfl⟩),
            by rw [ih a z x y ha (by omega) (by omega)]; simp [hw]⟩
        · have := lt_of_mem_opts hz
          exact ⟨_, Or.inr (Or.inr (Or.inl ⟨z, hz, rfl⟩)),
            by rw [ih a b z y ha hb (by omega)]; simp [hw]⟩
        · have := lt_of_mem_opts hz
          exact ⟨_, Or.inr (Or.inr (Or.inr ⟨z, hz, rfl⟩)),
            by rw [ih a b x z ha hb (by omega)]; simp [hw]⟩
    rw [hex]
    simp only [or_assoc]

theorem winning_iff {a b x y : ℕ} (ha : a < 3) (hb : b < 3) :
    winning [a, b, x, y] ↔ out a b x y = true := by
  unfold winning
  exact wins_iff _ a b x y ha hb (by simp; omega)

end C123

open C123 in
theorem solution (a b m d : ℕ) (hab : a ≤ b) (hb : b ≤ 2) :
    winning [a,b,m,m+d] ↔
      winning [a,b,normalize 19 m,normalize 19 m+normalize 6 d] := by
  rw [winning_iff (by omega) (by omega), winning_iff (by omega) (by omega)]
  apply Eq.congr_left
  by_cases h1 : m < 19 <;> by_cases h2 : d < 6 <;>
    simp only [Prove2MeLiang03123.normalize, h1, h2, if_true, if_false] <;> (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
