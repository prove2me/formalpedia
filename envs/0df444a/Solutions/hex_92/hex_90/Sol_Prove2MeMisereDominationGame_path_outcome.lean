-- Prove2me | solution 1 for Prove2MeMisereDominationGame.path_outcome
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:19:56.192496+00:00
-- url     : https://prove2.me/submissions/100d2173-c66f-4e75-a9ff-b5f5313f074b

import Definitions.hex_63.hex_7e.Def_Prove2MeMisereDominationGame

open Prove2MeMisereDominationGame Multiset

namespace MiserePath

-- Length zero represents a vacuous piece left by a cut.
abbrev Heaps := Multiset ℕ

def w (x : ℕ) : ℕ := if x = 2 ∨ x = 3 then 1 else x / 2 - 2

def W (s : Heaps) := (s.map w).sum

@[simp] lemma w_zero : w 0 = 0 := rfl
@[simp] lemma W_zero : W 0 = 0 := by simp [W]
@[simp] lemma W_cons (x : ℕ) (s : Heaps) : W (x ::ₘ s) = w x + W s := by simp [W]

lemma good (x : ℕ) : w x = 0 ↔ x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 5 := by
  unfold w; split <;> omega

lemma w_le {s : Heaps} {x : ℕ} (hx : x ∈ s) : w x ≤ W s := by
  obtain ⟨t, rfl⟩ := exists_cons_of_mem hx
  simp

lemma length_le {s : Heaps} {x : ℕ} (hx : x ∈ s) : x ≤ s.sum := by
  obtain ⟨t, rfl⟩ := exists_cons_of_mem hx
  simp

lemma pick {s : Heaps} (hs : 0 < s.sum) : ∃ x ∈ s, 0 < x := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons a s ih =>
    by_cases ha : 0 < a
    · exact ⟨a, mem_cons_self .., ha⟩
    rw [sum_cons] at hs
    obtain ⟨x,hx,h⟩ := ih (by omega)
    exact ⟨x, mem_cons_of_mem hx, h⟩

lemma pick_weight {s : Heaps} (hs : 0 < W s) : ∃ x ∈ s, 0 < w x := by
  obtain ⟨y,hy,h⟩ := pick (s := s.map w) hs
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact ⟨x,hx,h⟩

lemma pick_odd {s : Heaps} (hs : s.sum % 2 = 1) : ∃ x ∈ s, x % 2 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons a s ih =>
    by_cases ha : a % 2 = 1
    · exact ⟨a, mem_cons_self .., ha⟩
    rw [sum_cons] at hs
    obtain ⟨x,hx,h⟩ := ih (by omega)
    exact ⟨x, mem_cons_of_mem hx, h⟩

-- The two parts of the even-length rule use the parity of the virtual weight.
def Dom (s : Heaps) : Prop := W s % 2 = 1 ∧ ∃ x ∈ s, W s + 3 + 2 * (x % 2) ≤ 2 * w x

def Center (s : Heaps) : Prop :=
  W s % 2 = 0 ∧ 0 < W s ∧ ∀ x ∈ s, w x < W s ∧ 2 * w x ≤ W s + 2 * (x % 2)

def P (s : Heaps) : Prop :=
  (s.sum % 2 = 1 ∧ W s = 0) ∨ (s.sum % 2 = 0 ∧ (Dom s ∨ Center s))

lemma big {s : Heaps} : Dom s ∨ Center s → 2 ≤ W s := by
  rintro (⟨_, x, hx, h⟩ | ⟨_, _, _⟩)
  · have := w_le hx; omega
  · omega

lemma P_pos {s : Heaps} (hp : P s) : 0 < s.sum := by
  rcases hp with ⟨_,_⟩ | ⟨_,h⟩
  · omega
  have := big h
  obtain ⟨x,hx,hx'⟩ := pick_weight (s := s) (by omega)
  have := length_le hx
  have := good x
  omega

lemma solo {x : ℕ} {s : Heaps} (hs : W s = 0) :
    (Dom (x ::ₘ s) ∨ Center (x ::ₘ s)) ↔ w x % 2 = 1 ∧ 3 + 2 * (x % 2) ≤ w x := by
  constructor
  · rintro (⟨h, y, hy, h'⟩ | ⟨_, _, h⟩)
    · simp only [W_cons, hs] at h h'
      rcases mem_cons.mp hy with rfl | hy
      · omega
      · have := w_le hy; omega
    · have := (h x (mem_cons_self ..)).1
      rw [W_cons] at this
      omega
  · rintro ⟨h,h'⟩
    left
    exact ⟨by rw [W_cons]; omega, x, mem_cons_self .., by rw [W_cons]; omega⟩

@[simp] lemma P_zero_cons (s : Heaps) : P (0 ::ₘ s) ↔ P s := by
  simp [P, Dom, Center, mem_cons, or_and_right, exists_or]

def Legal (x a b : ℕ) : Prop :=
  x = a + b + 3 ∨ ((a = 0 ∨ b = 0) ∧ (x = a + b + 1 ∨ x = a + b + 2))

def Move (s t : Heaps) : Prop :=
  ∃ x r a b, s = x ::ₘ r ∧ t = a ::ₘ b ::ₘ r ∧ Legal x a b

lemma Move.lt {s t : Heaps} (m : Move s t) : t.sum < s.sum := by
  obtain ⟨x,r,a,b,rfl,rfl,h⟩ := m
  simp only [sum_cons]; unfold Legal at h; omega

-- Decrementing a single virtual pile cannot join two losing even positions.
lemma adjacent {x y : ℕ} {s : Heaps} (hw : w x = w y + 1) (he : x % 2 = y % 2)
    (hx : Dom (x ::ₘ s) ∨ Center (x ::ₘ s)) (hy : Dom (y ::ₘ s) ∨ Center (y ::ₘ s)) : False := by
  rcases hx with ⟨hx,z,hz,d⟩ | ⟨hx,_,cx⟩ <;>
    rcases hy with ⟨hy,u,hu,e⟩ | ⟨hy,_,cy⟩ <;> rw [W_cons] at hx hy
  · omega
  · rw [W_cons] at d
    rcases mem_cons.mp hz with rfl | hz
    · have := (cy y (mem_cons_self ..)).2; rw [W_cons] at this; omega
    · have := (cy z (mem_cons_of_mem hz)).2; rw [W_cons] at this; omega
  · rw [W_cons] at e
    rcases mem_cons.mp hu with rfl | hu
    · have := (cx x (mem_cons_self ..)).2; rw [W_cons] at this; omega
    · have := (cx u (mem_cons_of_mem hu)).2; rw [W_cons] at this; omega
  · omega

lemma no_two {x y : ℕ} {s : Heaps} (h : x = y + 2) (px : P (x ::ₘ s)) (py : P (y ::ₘ s)) : False := by
  have hw : w x = w y + 1 ∨ w y = w x + 1 := by unfold w; split_ifs <;> omega
  rcases px with ⟨hx,dx⟩ | ⟨hx,dx⟩ <;> rcases py with ⟨hy,dy⟩ | ⟨hy,dy⟩ <;>
    rw [sum_cons] at hx hy
  · rw [W_cons] at dx dy; omega
  · omega
  · omega
  · rcases hw with hw | hw
    · exact adjacent hw (by omega) dx dy
    · exact adjacent hw (by omega) dy dx

lemma no_odd {x a b : ℕ} {s : Heaps} (hl : Legal x a b) (ho : x ≠ a + b + 2)
    (px : P (x ::ₘ s)) (py : P (a ::ₘ b ::ₘ s)) : False := by
  unfold Legal at hl
  rcases px with ⟨hx,dx⟩ | ⟨hx,dx⟩ <;> rcases py with ⟨hy,dy⟩ | ⟨hy,dy⟩ <;>
    simp only [sum_cons] at hx hy
  · omega
  · have hv := big dy
    simp only [W_cons] at dx hv
    have := (good x).mp (by omega)
    unfold w at hv; split_ifs at hv <;> omega
  · simp only [W_cons] at dy
    have ha := (good a).mp (by omega)
    have hb := (good b).mp (by omega)
    have hd := (solo (s := s) (by omega)).mp dx
    unfold w at hd; split_ifs at hd <;> omega
  · omega

lemma independent {s t : Heaps} (m : Move s t) (p : P s) : ¬ P t := by
  obtain ⟨x,r,a,b,rfl,rfl,h⟩ := m
  intro q
  by_cases ht : x = a + b + 2
  · have : a = 0 ∨ b = 0 := by unfold Legal at h; omega
    rcases this with rfl | rfl
    · exact no_two (by omega) p ((P_zero_cons _).mp q)
    · rw [cons_swap, P_zero_cons] at q
      exact no_two (by omega) p q
  exact no_odd h ht p q

def Can (s : Heaps) := ∃ t, Move s t ∧ P t

lemma trim {x : ℕ} {s : Heaps} (a : ℕ) (h : a < x ∧ x ≤ a + 3) (p : P (a ::ₘ s)) : Can (x ::ₘ s) :=
  ⟨_, ⟨x,s,0,a,rfl,rfl, by unfold Legal; omega⟩, (P_zero_cons _).mpr p⟩

lemma cut {x : ℕ} {s : Heaps} (a b : ℕ) (h : x = a + b + 3) (p : P (a ::ₘ b ::ₘ s)) : Can (x ::ₘ s) :=
  ⟨_, ⟨x,s,a,b,rfl,rfl,Or.inl h⟩, p⟩

lemma all_good {s : Heaps} (hs : 0 < s.sum) (he : s.sum % 2 = 0) (hw : W s = 0) : Can s := by
  obtain ⟨x,hx,h⟩ := pick hs
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
  rw [sum_cons] at he; rw [W_cons] at hw
  have hg := (good x).mp (by omega)
  rcases hg with rfl | rfl | rfl | rfl
  · omega
  · apply trim 0 (by omega); left; rw [sum_cons, W_cons, w_zero]; omega
  · apply trim 1 (by omega); left; rw [sum_cons, W_cons, show w 1 = 0 by rfl]; omega
  · apply trim 4 (by omega); left; rw [sum_cons, W_cons, show w 4 = 0 by rfl]; omega

lemma solo_good {s : Heaps} {x : ℕ} (hs : W s = 0) (he : (x + s.sum) % 2 = 0)
    (h : x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 11 ∨ x = 12 ∨ x = 13) : Can (x ::ₘ s) := by
  have move : ∀ a b, Legal x a b → (x = a + b + 1 ∨ x = a + b + 3) → w a = 0 → w b = 0 → Can (x ::ₘ s) := by
    intro a b l hl ha hb
    refine ⟨_, ⟨x,s,a,b,rfl,rfl,l⟩, Or.inl ?_⟩
    constructor
    · rw [sum_cons, sum_cons]
      rcases hl with rfl | rfl <;> omega
    · simp only [W_cons, ha, hb, hs, add_zero]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact move 1 0 (Or.inr ⟨Or.inr rfl,Or.inl rfl⟩) (Or.inl rfl) rfl rfl
  · exact move 0 0 (Or.inl rfl) (Or.inr rfl) rfl rfl
  · exact move 5 0 (Or.inr ⟨Or.inr rfl,Or.inl rfl⟩) (Or.inl rfl) rfl rfl
  · exact move 4 0 (Or.inl rfl) (Or.inr rfl) rfl rfl
  · exact move 5 0 (Or.inl rfl) (Or.inr rfl) rfl rfl
  · exact move 5 1 (Or.inl rfl) (Or.inr rfl) rfl rfl
  · exact move 4 4 (Or.inl rfl) (Or.inr rfl) rfl rfl
  · exact move 4 5 (Or.inl rfl) (Or.inr rfl) rfl rfl
  · exact move 5 5 (Or.inl rfl) (Or.inr rfl) rfl rfl

lemma pair_center {s : Heaps} {a b : ℕ} (hs : W s = 0) (he : (a + (b + s.sum)) % 2 = 0)
    (ha : 0 < w a) (hb : w a = w b) : P (a ::ₘ b ::ₘ s) := by
  refine Or.inr ⟨by simpa only [sum_cons], Or.inr ?_⟩
  simp only [Center, W_cons, hs, forall_mem_cons]
  refine ⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  intro z hz; have := w_le hz; omega

lemma solo_move {s : Heaps} {x : ℕ} (hs : W s = 0) (hx : 0 < w x)
    (hn : ¬ (Dom (x ::ₘ s) ∨ Center (x ::ₘ s))) : Can (x ::ₘ s) := by
  rw [solo hs] at hn
  have reach : ∀ a, (a < x ∧ x ≤ a + 3) → (a + s.sum) % 2 = 0 →
      w a % 2 = 1 → 3 + 2 * (a % 2) ≤ w a → Can (x ::ₘ s) := by
    intro a h he ha hb
    exact trim a h (Or.inr ⟨by simpa only [sum_cons], (solo hs).mpr ⟨ha,hb⟩⟩)
  by_cases he : (x + s.sum) % 2 = 0
  · by_cases h : 4 + 2 * (x % 2) ≤ w x
    · have hx2 : 2 ≤ x := by unfold w at h; split at h <;> omega
      apply reach (x - 2) (by omega) (by omega)
      all_goals unfold w at *; split_ifs at * <;> omega
    apply solo_good hs he
    unfold w at hx hn h; split_ifs at * <;> omega
  by_cases h1 : w x = 1
  · apply trim (x - 2) (by unfold w at h1; split at h1 <;> omega)
    left; rw [W_cons, sum_cons, hs]; unfold w at h1 ⊢; split_ifs at * <;> omega
  by_cases h : x = 8 ∨ x = 9 ∨ x = 12
  · rcases h with rfl | rfl | rfl
    · exact cut 2 3 rfl (pair_center hs (by omega) (by decide) rfl)
    · exact cut 3 3 rfl (pair_center hs (by omega) (by decide) rfl)
    · exact cut 3 6 rfl (pair_center hs (by omega) (by decide) rfl)
  have hx3 : 3 ≤ x := by unfold w at hx h1; split_ifs at * <;> omega
  by_cases ho : x % 2 = 0 ∨ w x = 3
  · apply reach (x - 1) (by omega) (by omega)
    all_goals unfold w at *; split_ifs at * <;> omega
  · apply reach (x - 3) (by omega) (by omega)
    all_goals unfold w at *; split_ifs at * <;> omega

-- Odd total length: use an odd heap to change the parity without losing the virtual outcome.
lemma flip_odd {s : Heaps} (hs : s.sum % 2 = 1) (hv : Dom s ∨ Center s) : Can s := by
  obtain ⟨x,hx,ho⟩ := pick_odd hs
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
  rw [sum_cons] at hs
  have hw : w (x - 1) = w x := by unfold w; split_ifs <;> omega
  have flip : Dom ((x-1) ::ₘ r) ∨ Center ((x-1) ::ₘ r) → Can (x ::ₘ r) :=
    fun h => trim (x-1) (by omega) (Or.inr ⟨by rw [sum_cons]; omega, h⟩)
  rcases hv with ⟨hp,y,hy,d⟩ | ⟨hp,hw',c⟩
  · apply flip; left; rw [W_cons] at hp d
    refine ⟨by rw [W_cons]; omega, ?_⟩
    rcases mem_cons.mp hy with rfl | hy
    · exact ⟨_,mem_cons_self .., by rw [W_cons]; omega⟩
    · exact ⟨_,mem_cons_of_mem hy, by rw [W_cons]; omega⟩
  · simp only [W_cons, forall_mem_cons] at hp hw' c
    by_cases hd : w x ≤ W r
    · apply flip; right; simp only [Center, W_cons, forall_mem_cons, hw]
      exact ⟨hp,hw',⟨c.1.1,by omega⟩,c.2⟩
    have he : w x = W r + 2 := by omega
    have hx3 : 3 ≤ w x := by omega
    have hx' : 11 ≤ x := by unfold w at hx3; split at hx3 <;> omega
    have hk : w (x-4) = W r := by unfold w at he ⊢; split_ifs at * <;> omega
    apply cut 1 (x-4) (by omega)
    refine Or.inr ⟨by simp only [sum_cons]; omega, Or.inr ?_⟩
    simp only [Center, W_cons, show w 1 = 0 by rfl, hk, forall_mem_cons]
    refine ⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    intro z hz; have := w_le hz; omega

lemma lower (x z : ℕ) (hx : 0 < w x) :
    ∃ y, (y < x ∧ x ≤ y + 3) ∧ (y + z) % 2 = 0 ∧ w y + 1 = w x := by
  by_cases he : (x + z) % 2 = 0
  · use x - 2; unfold w at *; split_ifs at * <;> omega
  by_cases ho : x % 2 = 0
  · use x - 1; unfold w at *; split_ifs at * <;> omega
  · use x - 3; unfold w at *; split_ifs at * <;> omega

lemma multiple {s : Heaps} {x : ℕ} (hs : 0 < W s) (hx : 0 < w x)
    (hm : ∀ y ∈ s, w y ≤ w x) (hn : ¬ (Dom (x ::ₘ s) ∨ Center (x ::ₘ s))) : Can (x ::ₘ s) := by
  by_cases he : (w x + W s) % 2 = 0
  · have hd : W s + 2 + 2 * (x % 2) ≤ w x := by
      by_contra! h
      apply hn; right
      simp only [Center, W_cons, forall_mem_cons]
      refine ⟨he, by omega, ⟨by omega, by omega⟩, ?_⟩
      intro y hy; have := hm y hy; have := w_le hy; omega
    obtain ⟨y,hy,h⟩ := pick_weight hs
    obtain ⟨r,rfl⟩ := exists_cons_of_mem hy
    rw [W_cons] at hd he
    rw [cons_swap]
    obtain ⟨k,hk,he',hw⟩ := lower y (x + r.sum) h
    apply trim k hk
    refine Or.inr ⟨by simpa only [sum_cons], Or.inl ⟨?_,x,mem_cons_of_mem (mem_cons_self ..),?_⟩⟩
    all_goals simp only [W_cons]; omega
  have hd : w x ≤ W s + 1 + 2 * (x % 2) := by
    by_contra! h
    exact hn (Or.inl ⟨by rw [W_cons]; omega, x, mem_cons_self .., by rw [W_cons]; omega⟩)
  by_cases h : W s + 1 < w x ∧ (x + s.sum) % 2 = 1
  · have ho : x % 2 = 1 := by omega
    have hw : w (x - 1) = w x := by unfold w; split_ifs <;> omega
    apply trim (x-1) (by omega)
    refine Or.inr ⟨by rw [sum_cons]; omega, Or.inl ⟨?_,_,mem_cons_self ..,?_⟩⟩
    all_goals rw [W_cons]; omega
  obtain ⟨k,hk,he',hw⟩ := lower x s.sum hx
  have hk' : w x ≤ W s + 1 + 2 * (k % 2) := by omega
  apply trim k hk
  refine Or.inr ⟨by simpa only [sum_cons], Or.inr ?_⟩
  simp only [Center, W_cons, forall_mem_cons]
  refine ⟨by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
  intro y hy; have := hm y hy; have := w_le hy; omega

lemma move_to_P {s : Heaps} (hs : 0 < s.sum) (hn : ¬ P s) : Can s := by
  by_cases hw : W s = 0
  · apply all_good hs _ hw
    by_contra h; exact hn (Or.inl ⟨by omega,hw⟩)
  by_cases hv : Dom s ∨ Center s
  · apply flip_odd _ hv
    by_contra h; exact hn (Or.inr ⟨by omega,hv⟩)
  obtain ⟨a,ha,h⟩ := pick_weight (s := s) (by omega)
  obtain ⟨x,hx,hm⟩ := s.toFinset.exists_max_image w ⟨a,mem_toFinset.mpr ha⟩
  have hx' := lt_of_lt_of_le h (hm a (mem_toFinset.mpr ha))
  obtain ⟨r,rfl⟩ := exists_cons_of_mem (mem_toFinset.mp hx)
  by_cases hr : W r = 0
  · exact solo_move hr hx' hv
  exact multiple (by omega) hx' (fun y hy => hm y (mem_toFinset.mpr (mem_cons_of_mem hy))) hv

-- Runs occupy the half-open intervals [a,a+x) in the original path.
abbrev Run := ℕ × ℕ
abbrev Runs := Multiset Run

def lengths (r : Runs) : Heaps := r.map Prod.snd

@[simp] lemma lengths_cons (a x : ℕ) (r : Runs) :
    lengths ((a,x) ::ₘ r) = x ::ₘ lengths r := by simp [lengths]

def Inside (i : Run) (z : ℕ) := i.1 ≤ z ∧ z < i.1 + i.2
def Apart (i j : Run) := i.2 = 0 ∨ j.2 = 0 ∨ i.1 + i.2 + 2 ≤ j.1 ∨ j.1 + j.2 + 2 ≤ i.1

local instance : Std.Symm Apart where
  symm _ _ h := by unfold Apart at *; omega

lemma apart_cons (i : Run) (r : Runs) :
    (i ::ₘ r).Pairwise Apart ↔ (∀ j ∈ r, Apart i j) ∧ r.Pairwise Apart := by
  refine Quotient.inductionOn' r ?_
  intro l
  change (i ::ₘ (l : Runs)).Pairwise Apart ↔ (∀ j ∈ (l : Runs), Apart i j) ∧ (l : Runs).Pairwise Apart
  simp only [cons_coe, pairwise_coe_iff_pairwise, List.pairwise_cons, mem_coe]

def Live (r : Runs) (z : ℕ) := ∃ i ∈ r, Inside i z

lemma live_cons (i : Run) (r : Runs) (z : ℕ) :
    Live (i ::ₘ r) z ↔ Inside i z ∨ Live r z := by
  simp [Live, mem_cons, or_and_right, exists_or]

variable {n : ℕ} {S : Set (Fin n)}

structure Layout (r : Runs) (S : Set (Fin n)) : Prop where
  bound : ∀ i ∈ r, i.1 + i.2 ≤ n
  sep : r.Pairwise Apart
  live : ∀ z : Fin n, z ∉ S ↔ Live r z.val

def Touch (a x v : ℕ) : Prop := 0 < x ∧ a ≤ v+1 ∧ v ≤ a+x

lemma next_mem (S : Set (Fin n)) (z v : Fin n) :
    z ∈ nextDominated (pathEdge n) S v ↔ z ∈ S ∨ (z.val ≤ v.val+1 ∧ v.val ≤ z.val+1) := by
  simp only [nextDominated, Set.mem_union, Set.mem_ofPred_eq, pathEdge, Fin.ext_iff]
  apply or_congr_right; omega

lemma touch_legal {a x v : ℕ} (h : Touch a x v) :
    Legal x (v-1-a) (a+x-(v+2)) := by
  unfold Legal; unfold Touch at h; omega

lemma play {a x : ℕ} {r : Runs} (h : Layout ((a,x) ::ₘ r) S) (v : Fin n)
    (ht : Touch a x v.val) :
    S ⊂ nextDominated (pathEdge n) S v ∧
    ∃ t, Layout t (nextDominated (pathEdge n) S v) ∧
      lengths t = (v.val-1-a) ::ₘ (a+x-(v.val+2)) ::ₘ lengths r := by
  have hb := forall_mem_cons.mp h.bound
  have hp := (apart_cons ..).mp h.sep
  simp only at hb
  unfold Touch at ht
  constructor
  · refine ⟨fun z hz => (next_mem S z v).mpr (Or.inl hz), ?_⟩
    let z : Fin n := ⟨max a (v.val - 1), by omega⟩
    have hz : z ∉ S := by
      rw [h.live, live_cons]
      left; simp only [Inside, z]; omega
    intro hsub
    apply hz; apply hsub; rw [next_mem]; right; simp only [z]; omega
  · refine ⟨(a,v.val-1-a) ::ₘ (min n (v.val+2),a+x-(v.val+2)) ::ₘ r, ?_, by simp only [lengths_cons]⟩
    constructor
    · simp only [forall_mem_cons]
      refine ⟨by omega, ?_, hb.2⟩
      omega
    · simp only [apart_cons, forall_mem_cons]
      refine ⟨⟨?_, ?_⟩, ?_, hp.2⟩
      · simp only [Apart]; omega
      · intro j hj; have := hp.1 j hj; simp only [Apart] at this ⊢; omega
      · intro j hj; have := hp.1 j hj; simp only [Apart] at this ⊢; omega
    · intro z
      rw [next_mem, not_or, h.live, live_cons, live_cons, live_cons]
      by_cases hz : Live r z.val
      · obtain ⟨j,hj,hj'⟩ := hz
        have := hp.1 j hj
        have hz : Live r z.val := ⟨j,hj,hj'⟩
        simp only [Inside, Apart] at hj' this ⊢
        refine ⟨fun _ => Or.inr (Or.inr hz), fun _ => ⟨Or.inr hz, ?_⟩⟩
        omega
      · simp only [Inside, hz, or_false]; omega

lemma realize {a x l b : ℕ} (hb : a+x ≤ n) (hx : x < n) (hl : Legal x l b) :
    ∃ v : Fin n, Touch a x v.val ∧
      ((v.val-1-a = l ∧ a+x-(v.val+2) = b) ∨ (v.val-1-a = b ∧ a+x-(v.val+2) = l)) := by
  unfold Legal at hl
  by_cases h : x = l+b+3
  · use ⟨a+l+1, by omega⟩; simp only [Touch]; omega
  by_cases h' : x = l+b+2
  · use ⟨a, by omega⟩; simp only [Touch]; omega
  by_cases ha : a = 0
  · use ⟨a+x, by omega⟩; simp only [Touch]; omega
  · use ⟨a-1, by omega⟩; simp only [Touch]; omega

lemma move_play {r : Runs} {s : Heaps} (h : Layout r S) (hr : (lengths r).sum < n)
    (m : Move (lengths r) s) : ∃ v : Fin n, S ⊂ nextDominated (pathEdge n) S v ∧
      ∃ t, Layout t (nextDominated (pathEdge n) S v) ∧ lengths t = s := by
  obtain ⟨x,q,l,b,he,rfl,hl⟩ := m
  have hx : x ∈ lengths r := by rw [he]; exact mem_cons_self ..
  have hx' := length_le hx
  obtain ⟨⟨a,y⟩,hy,rfl⟩ := mem_map.mp hx
  obtain ⟨r',rfl⟩ := exists_cons_of_mem hy
  rw [lengths_cons, cons_inj_right] at he
  subst q
  have hb := h.bound _ (mem_cons_self ..)
  obtain ⟨v,hv,he⟩ := realize hb (lt_of_le_of_lt hx' hr) hl
  obtain ⟨hs,t,ht,e⟩ := play h v hv
  refine ⟨v,hs,t,ht,?_⟩
  rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [e,h₁,h₂]
  · rw [e,h₁,h₂,cons_swap]

lemma play_move {r : Runs} (h : Layout r S) {v : Fin n} (hv : S ⊂ nextDominated (pathEdge n) S v) :
    ∃ t, Layout t (nextDominated (pathEdge n) S v) ∧ Move (lengths r) (lengths t) := by
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hv.2
  have hn := (next_mem S z v).mp hz
  obtain ⟨⟨a,x⟩,hi,hi'⟩ := (h.live z).mp hz'
  obtain ⟨r',rfl⟩ := exists_cons_of_mem hi
  have := hn.resolve_left hz'
  have ht : Touch a x v.val := by simp only [Inside] at hi'; unfold Touch; omega
  obtain ⟨_,t,h',e⟩ := play h v ht
  exact ⟨t,h',x,lengths r',_,_,lengths_cons ..,e,touch_legal ht⟩

lemma loss_iff {r : Runs} {k : ℕ} (h : Layout r S) (hk : (lengths r).sum ≤ k) (hn : k < n) :
    (¬ wins k (pathEdge n) S) ↔ P (lengths r) := by
  induction k generalizing r S with
  | zero =>
    constructor
    · exact fun hw => False.elim (hw (by simp [wins]))
    · intro p; have := P_pos p; omega
  | succ k ih =>
    rw [wins]
    constructor
    · intro hl
      by_contra hp
      have hpos : 0 < (lengths r).sum := by
        by_contra! hz
        apply hl; left; apply Set.eq_univ_of_forall
        intro z; by_contra hz'
        obtain ⟨i,hi,hi'⟩ := (h.live z).mp hz'
        have := length_le (s := lengths r) (mem_map_of_mem Prod.snd hi)
        unfold Inside at hi'; omega
      obtain ⟨s,m,p⟩ := move_to_P hpos hp
      obtain ⟨v,hv,t,ht,rfl⟩ := move_play h (by omega) m
      have := m.lt
      exact hl (Or.inr ⟨v,hv,(ih ht (by omega) (by omega)).mpr p⟩)
    · intro p hw
      rcases hw with hS | ⟨v,hv,hl⟩
      · obtain ⟨x,hx,hx'⟩ := pick (P_pos p)
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        have := h.bound i hi
        let z : Fin n := ⟨i.1, by omega⟩
        have hz := (h.live z).mpr ⟨i,hi,by simp only [Inside,z]; omega⟩
        exact hz (by rw [hS]; trivial)
      · obtain ⟨t,ht,m⟩ := play_move h hv
        have := m.lt
        exact independent m p ((ih ht (by omega) (by omega)).mp hl)

-- The first move is the only one made without a border.
lemma opening (hn : 1 ≤ n) :
    wins n (pathEdge n) ∅ ↔ ∃ v : Fin n, P ((v.val-1) ::ₘ (n-(v.val+2)) ::ₘ 0) := by
  have h : Layout ((0,n) ::ₘ 0) (∅ : Set (Fin n)) := by
    constructor
    · simp
    · rw [apart_cons]; simp [pairwise_zero]
    · intro z; rw [live_cons]; simp [Inside, z.isLt]
  have opt (v : Fin n) : (∅ : Set (Fin n)) ⊂ nextDominated (pathEdge n) ∅ v ∧
      ((¬ wins (n-1) (pathEdge n) (nextDominated (pathEdge n) ∅ v)) ↔
        P ((v.val-1) ::ₘ (n-(v.val+2)) ::ₘ 0)) := by
    obtain ⟨hs,t,ht,e⟩ := play h v (by unfold Touch; omega)
    simp only [Nat.sub_zero, zero_add, lengths, Multiset.map_zero] at e
    refine ⟨hs,?_⟩
    rw [loss_iff ht (by rw [show lengths t = _ from e]; simp only [sum_cons, sum_zero]; omega)
      (by omega), show lengths t = _ from e]
  cases n with
  | zero => omega
  | succ k =>
    rw [wins]
    constructor
    · rintro (h0 | ⟨v,_,hl⟩)
      · have : (0 : Fin (k+1)) ∈ (∅ : Set (Fin (k+1))) := by rw [h0]; trivial
        exact False.elim this
      · exact ⟨v,(opt v).2.mp hl⟩
    · rintro ⟨v,p⟩
      exact Or.inr ⟨v,(opt v).1,(opt v).2.mpr p⟩

lemma single (x : ℕ) : P (x ::ₘ 0) ↔ x = 1 ∨ x = 5 ∨ (10 ≤ x ∧ x % 4 = 2) := by
  rw [P, solo W_zero, W_cons, W_zero, sum_cons, sum_zero]
  unfold w; split <;> omega

lemma no_opening (hn : n = 1 ∨ n = 5 ∨ n % 4 = 2) (v : Fin n) :
    ¬ P ((v.val-1) ::ₘ (n-(v.val+2)) ::ₘ 0) := by
  by_cases h : v.val ≤ 1
  · rw [show v.val-1 = 0 by omega, P_zero_cons, single]; omega
  by_cases h' : n ≤ v.val+2
  · rw [show n-(v.val+2) = 0 by omega, cons_swap, P_zero_cons, single]; omega
  rintro (⟨hs,hw⟩ | ⟨hs,hv⟩)
  · simp only [sum_cons, sum_zero, W_cons, W_zero] at hs hw
    have := (good (v.val-1)).mp (by omega)
    have := (good (n-(v.val+2))).mp (by omega)
    omega
  · have hw := big hv
    simp only [sum_cons, sum_zero, W_cons, W_zero] at hs hw
    unfold w at hw; split_ifs at hw <;> omega

lemma find_opening (hn : 1 ≤ n) (h : ¬ (n = 1 ∨ n = 5 ∨ n % 4 = 2)) :
    ∃ v : Fin n, P ((v.val-1) ::ₘ (n-(v.val+2)) ::ₘ 0) := by
  by_cases he : n = 3 ∨ n = 7 ∨ (12 ≤ n ∧ n % 4 = 0)
  · use ⟨0,by omega⟩
    rw [show (⟨0,by omega⟩ : Fin n).val - 1 = 0 by rfl, P_zero_cons, single]; simp only; omega
  by_cases hi : n = 4 ∨ n = 8 ∨ (13 ≤ n ∧ n % 4 = 1)
  · use ⟨1,by omega⟩
    rw [show (⟨1,by omega⟩ : Fin n).val - 1 = 0 by rfl, P_zero_cons, single]; simp only; omega
  by_cases h11 : n = 11
  · subst n; use ⟨3,by decide⟩; exact pair_center W_zero (by simp) (by decide) rfl
  use ⟨(n-1)/2,by omega⟩
  simp only
  apply pair_center W_zero
  · rw [sum_zero]; omega
  · unfold w; split <;> omega
  · rw [show (n-1)/2-1 = n-((n-1)/2+2) by omega]

end MiserePath

open MiserePath

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (¬ wins n (pathEdge n) ∅) ↔ n=1 ∨ n=5 ∨ n%4=2 := by
  rw [opening hn]
  constructor
  · intro h; by_contra he; exact h (find_opening hn he)
  · rintro h ⟨v,p⟩; exact no_opening h v p
