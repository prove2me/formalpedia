-- Prove2me | solution 1 for DCPSim.theorem_A_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:39:32.66268+00:00
-- url     : https://prove2.me/submissions/f2e1298a-1591-48fb-9e3b-665cdac1a176

import Mathlib
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly

namespace P2M_a7386f08

open DCPSim

variable {n : ℕ}

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem bitCast_eq {k : ℕ} (a : ZMod 2) : (bitCast a : ZMod (2 ^ k)) = if a = 1 then 1 else 0 := by
  rcases zmod2_cases a with rfl | rfl
  · simp [bitCast]
  · simp [bitCast, ZMod.val_one]

theorem bitCast_add {k : ℕ} (a c : ZMod 2) : (bitCast (a + c) : ZMod (2 ^ k)) =
    bitCast a + bitCast c - 2 * (bitCast a * bitCast c) := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;>
    simp [bitCast_eq, h11]; ring

theorem two_pow_eq_zero {k j : ℕ} (h : k ≤ j) : (2 : ZMod (2 ^ k)) ^ j = 0 := by
  have : (2 : ZMod (2 ^ k)) ^ k = 0 := by
    have := ZMod.natCast_self (2 ^ k)
    push_cast at this
    exact this
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, this, zero_mul]

theorem dot_add (u u' x : Bits n) : dot (u + u') x = dot u x + dot u' x := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [add_mul]

theorem dot_zero (x : Bits n) : dot 0 x = 0 := by
  simp [dot]

theorem dot_single (a : Fin n) (x : Bits n) : dot (Pi.single a 1) x = x a := by
  unfold dot
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem monoA_single {k : ℕ} (a : Fin n) (x : Bits n) :
    (monoA {a} x : ZMod (2 ^ k)) = bitCast (x a) := by
  simp [monoA]

/-! ### Generic closure under `(f, g) ↦ 2 f g` -/

theorem mul_mem_span {k : ℕ} (G : Set (Bits n → ZMod (2 ^ k)))
    (hG : ∀ f ∈ G, ∀ g ∈ G, (fun y => 2 * (f y * g y)) ∈ Submodule.span (ZMod (2 ^ k)) G)
    {f g : Bits n → ZMod (2 ^ k)} (hf : f ∈ Submodule.span (ZMod (2 ^ k)) G)
    (hg : g ∈ Submodule.span (ZMod (2 ^ k)) G) :
    (fun y => 2 * (f y * g y)) ∈ Submodule.span (ZMod (2 ^ k)) G := by
  have key : ∀ g ∈ G, ∀ f ∈ Submodule.span (ZMod (2 ^ k)) G,
      (fun y => 2 * (f y * g y)) ∈ Submodule.span (ZMod (2 ^ k)) G := by
    intro g hg f hf
    induction hf using Submodule.span_induction with
    | mem f hf' => exact hG f hf' g hg
    | zero =>
      have : (fun y => 2 * ((0 : Bits n → ZMod (2 ^ k)) y * g y)) = 0 := by funext y; simp
      rw [this]; exact Submodule.zero_mem _
    | add f1 f2 _ _ h1 h2 =>
      have : (fun y => 2 * ((f1 + f2) y * g y)) =
          (fun y => 2 * (f1 y * g y)) + (fun y => 2 * (f2 y * g y)) := by
        funext y; simp only [Pi.add_apply]; ring
      rw [this]; exact Submodule.add_mem _ h1 h2
    | smul r f _ h =>
      have : (fun y => 2 * ((r • f) y * g y)) = r • (fun y => 2 * (f y * g y)) := by
        funext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this]; exact Submodule.smul_mem _ r h
  induction hg using Submodule.span_induction with
  | mem g hg' => exact key g hg' f hf
  | zero =>
    have : (fun y => 2 * (f y * (0 : Bits n → ZMod (2 ^ k)) y)) = 0 := by funext y; simp
    rw [this]; exact Submodule.zero_mem _
  | add g1 g2 _ _ h1 h2 =>
    have : (fun y => 2 * (f y * (g1 + g2) y)) =
        (fun y => 2 * (f y * g1 y)) + (fun y => 2 * (f y * g2 y)) := by
      funext y; simp only [Pi.add_apply]; ring
    rw [this]; exact Submodule.add_mem _ h1 h2
  | smul r g _ h =>
    have : (fun y => 2 * (f y * (r • g) y)) = r • (fun y => 2 * (f y * g y)) := by
      funext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ r h

/-! ### The weighted span `W` and the parity span `P` -/

def gensW (k n : ℕ) : Set (Bits n → ZMod (2 ^ k)) :=
  insert (fun _ => 1) {f | ∃ T : Finset (Fin n), T.Nonempty ∧
    f = fun y => (2 : ZMod (2 ^ k)) ^ (T.card - 1) * monoA T y}

def W (k n : ℕ) : Submodule (ZMod (2 ^ k)) (Bits n → ZMod (2 ^ k)) :=
  Submodule.span _ (gensW k n)

def gensP (k n : ℕ) : Set (Bits n → ZMod (2 ^ k)) :=
  insert (fun _ => 1) {f | ∃ u : Bits n, f = fun x => bitCast (dot u x)}

def P (k n : ℕ) : Submodule (ZMod (2 ^ k)) (Bits n → ZMod (2 ^ k)) :=
  Submodule.span _ (gensP k n)

theorem monoA_eq {k : ℕ} (T : Finset (Fin n)) (y : Bits n) :
    (monoA T y : ZMod (2 ^ k)) = if ∀ i ∈ T, y i = 1 then 1 else 0 := by
  unfold monoA
  simp only [bitCast_eq]
  rw [Finset.prod_boole]
  split_ifs <;> rfl

theorem monoA_mul {k : ℕ} (S T : Finset (Fin n)) (y : Bits n) :
    (monoA S y : ZMod (2 ^ k)) * monoA T y = monoA (S ∪ T) y := by
  rw [monoA_eq, monoA_eq, monoA_eq]
  have hu : (∀ i ∈ S ∪ T, y i = 1) ↔ (∀ i ∈ S, y i = 1) ∧ (∀ i ∈ T, y i = 1) := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (Finset.mem_union_left _ hi),
        fun i hi => h i (Finset.mem_union_right _ hi)⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact h1 i hi
      · exact h2 i hi
  by_cases hS : ∀ i ∈ S, y i = 1 <;> by_cases hT : ∀ i ∈ T, y i = 1
  · rw [if_pos hS, if_pos hT, if_pos (hu.mpr ⟨hS, hT⟩), mul_one]
  · rw [if_pos hS, if_neg hT, if_neg (fun h => hT (hu.mp h).2), mul_zero]
  · rw [if_neg hS, if_neg (fun h => hS (hu.mp h).1), zero_mul]
  · rw [if_neg hS, if_neg (fun h => hS (hu.mp h).1), zero_mul]

theorem W_const {k : ℕ} (r : ZMod (2 ^ k)) : (fun _ : Bits n => r) ∈ W k n := by
  have h1 : (fun _ : Bits n => (1 : ZMod (2 ^ k))) ∈ W k n :=
    Submodule.subset_span (Set.mem_insert _ _)
  have : (fun _ : Bits n => r) = r • (fun _ : Bits n => (1 : ZMod (2 ^ k))) := by
    funext y; simp
  rw [this]
  exact Submodule.smul_mem _ r h1

theorem W_mono {k : ℕ} (T : Finset (Fin n)) (hT : T.Nonempty) :
    (fun y : Bits n => (2 : ZMod (2 ^ k)) ^ (T.card - 1) * monoA T y) ∈ W k n :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨T, hT, rfl⟩)

theorem W_bit {k : ℕ} (j : Fin n) : (fun y : Bits n => (bitCast (y j) : ZMod (2 ^ k))) ∈ W k n := by
  have := W_mono (k := k) {j} (Finset.singleton_nonempty j)
  have e : (fun y : Bits n => (2 : ZMod (2 ^ k)) ^ (({j} : Finset (Fin n)).card - 1) * monoA {j} y) =
      (fun y : Bits n => (bitCast (y j) : ZMod (2 ^ k))) := by
    funext y
    simp [monoA]
  rwa [e] at this

theorem gensW_mul {k : ℕ} {f g : Bits n → ZMod (2 ^ k)} (hf : f ∈ gensW k n) (hg : g ∈ gensW k n) :
    (fun y => 2 * (f y * g y)) ∈ W k n := by
  have hfW : f ∈ W k n := Submodule.subset_span hf
  have hgW : g ∈ W k n := Submodule.subset_span hg
  rcases hf with rfl | ⟨S, hS, rfl⟩
  · have : (fun y => 2 * ((fun _ : Bits n => (1 : ZMod (2 ^ k))) y * g y)) =
        (2 : ZMod (2 ^ k)) • g := by
      funext y; simp
    rw [this]; exact Submodule.smul_mem _ _ hgW
  · rcases hg with rfl | ⟨T, hT, rfl⟩
    · have : (fun y => 2 * ((fun y => (2 : ZMod (2 ^ k)) ^ (S.card - 1) * monoA S y) y *
          (fun _ : Bits n => (1 : ZMod (2 ^ k))) y)) =
          (2 : ZMod (2 ^ k)) • (fun y => (2 : ZMod (2 ^ k)) ^ (S.card - 1) * monoA S y) := by
        funext y; simp
      rw [this]; exact Submodule.smul_mem _ _ hfW
    · have hs := hS.card_pos
      have ht := hT.card_pos
      have hu : (S ∪ T).Nonempty := hS.mono Finset.subset_union_left
      have hu1 := hu.card_pos
      have hu2 := Finset.card_union_le S T
      have : (fun y => 2 * ((fun y => (2 : ZMod (2 ^ k)) ^ (S.card - 1) * monoA S y) y *
          (fun y => (2 : ZMod (2 ^ k)) ^ (T.card - 1) * monoA T y) y)) =
          ((2 : ZMod (2 ^ k)) ^ (S.card + T.card - (S ∪ T).card)) •
            (fun y => (2 : ZMod (2 ^ k)) ^ ((S ∪ T).card - 1) * monoA (S ∪ T) y) := by
        funext y
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← monoA_mul]
        have e : (2 : ZMod (2 ^ k)) * ((2 : ZMod (2 ^ k)) ^ (S.card - 1) *
            (2 : ZMod (2 ^ k)) ^ (T.card - 1)) =
            (2 : ZMod (2 ^ k)) ^ (S.card + T.card - (S ∪ T).card) *
              (2 : ZMod (2 ^ k)) ^ ((S ∪ T).card - 1) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
          congr 1
          omega
        linear_combination (monoA S y * monoA T y : ZMod (2 ^ k)) * e
      rw [this]
      exact Submodule.smul_mem _ _ (W_mono _ hu)

theorem W_mul {k : ℕ} {f g : Bits n → ZMod (2 ^ k)} (hf : f ∈ W k n) (hg : g ∈ W k n) :
    (fun y => 2 * (f y * g y)) ∈ W k n :=
  mul_mem_span _ (fun _ hf _ hg => gensW_mul hf hg) hf hg

theorem P_const {k : ℕ} (r : ZMod (2 ^ k)) : (fun _ : Bits n => r) ∈ P k n := by
  have h1 : (fun _ : Bits n => (1 : ZMod (2 ^ k))) ∈ P k n :=
    Submodule.subset_span (Set.mem_insert _ _)
  have : (fun _ : Bits n => r) = r • (fun _ : Bits n => (1 : ZMod (2 ^ k))) := by
    funext y; simp
  rw [this]
  exact Submodule.smul_mem _ r h1

theorem P_par {k : ℕ} (u : Bits n) : (fun x : Bits n => (bitCast (dot u x) : ZMod (2 ^ k))) ∈ P k n :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨u, rfl⟩)

theorem gensP_mul {k : ℕ} {f g : Bits n → ZMod (2 ^ k)} (hf : f ∈ gensP k n) (hg : g ∈ gensP k n) :
    (fun y => 2 * (f y * g y)) ∈ P k n := by
  have hfP : f ∈ P k n := Submodule.subset_span hf
  have hgP : g ∈ P k n := Submodule.subset_span hg
  rcases hf with rfl | ⟨u, rfl⟩
  · have : (fun y => 2 * ((fun _ : Bits n => (1 : ZMod (2 ^ k))) y * g y)) =
        (2 : ZMod (2 ^ k)) • g := by
      funext y; simp
    rw [this]; exact Submodule.smul_mem _ _ hgP
  · rcases hg with rfl | ⟨u', rfl⟩
    · have : (fun y => 2 * ((fun x : Bits n => (bitCast (dot u x) : ZMod (2 ^ k))) y *
          (fun _ : Bits n => (1 : ZMod (2 ^ k))) y)) =
          (2 : ZMod (2 ^ k)) • (fun x : Bits n => (bitCast (dot u x) : ZMod (2 ^ k))) := by
        funext y; simp
      rw [this]; exact Submodule.smul_mem _ _ hfP
    · have : (fun y => 2 * ((fun x : Bits n => (bitCast (dot u x) : ZMod (2 ^ k))) y *
          (fun x : Bits n => (bitCast (dot u' x) : ZMod (2 ^ k))) y)) =
          (fun x : Bits n => (bitCast (dot u x) : ZMod (2 ^ k))) +
          (fun x : Bits n => (bitCast (dot u' x) : ZMod (2 ^ k))) -
          (fun x : Bits n => (bitCast (dot (u + u') x) : ZMod (2 ^ k))) := by
        funext y
        simp only [Pi.add_apply, Pi.sub_apply, dot_add, bitCast_add]
        ring
      rw [this]
      exact Submodule.sub_mem _ (Submodule.add_mem _ hfP (P_par u')) (P_par (u + u'))

theorem P_mul {k : ℕ} {f g : Bits n → ZMod (2 ^ k)} (hf : f ∈ P k n) (hg : g ∈ P k n) :
    (fun y => 2 * (f y * g y)) ∈ P k n :=
  mul_mem_span _ (fun _ hf _ hg => gensP_mul hf hg) hf hg

/-! ### `P ≤ W` and `W ≤ P` -/

theorem P_le_W {k : ℕ} : P k n ≤ W k n := by
  rw [P, Submodule.span_le]
  rintro f (rfl | ⟨u, rfl⟩)
  · exact W_const 1
  · have hrow : ∀ s : Finset (Fin n),
        (fun x : Bits n => (bitCast (∑ i ∈ s, u i * x i) : ZMod (2 ^ k))) ∈ W k n := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa [bitCast] using W_const (k := k) (n := n) 0
      | insert j s hj ih =>
        have hu : (fun x : Bits n => (bitCast (u j * x j) : ZMod (2 ^ k))) ∈ W k n := by
          rcases zmod2_cases (u j) with h | h
          · have : (fun x : Bits n => (bitCast (u j * x j) : ZMod (2 ^ k))) = 0 := by
              funext x; simp [h, bitCast]
            rw [this]; exact Submodule.zero_mem _
          · simp only [h, one_mul]
            exact W_bit j
        have e : (fun x : Bits n => (bitCast (∑ i ∈ insert j s, u i * x i) : ZMod (2 ^ k))) =
            (fun x : Bits n => (bitCast (u j * x j) : ZMod (2 ^ k))) +
            (fun x : Bits n => (bitCast (∑ i ∈ s, u i * x i) : ZMod (2 ^ k))) -
            (fun x => 2 * ((bitCast (u j * x j) : ZMod (2 ^ k)) *
              (bitCast (∑ i ∈ s, u i * x i) : ZMod (2 ^ k)))) := by
          funext x
          simp only [Pi.add_apply, Pi.sub_apply]
          rw [Finset.sum_insert hj, bitCast_add]
        rw [e]
        exact Submodule.sub_mem _ (Submodule.add_mem _ hu ih) (W_mul hu ih)
    exact hrow Finset.univ

theorem W_le_P {k : ℕ} : W k n ≤ P k n := by
  have hbit : ∀ a : Fin n, (fun x : Bits n => (bitCast (x a) : ZMod (2 ^ k))) ∈ P k n := by
    intro a
    have := P_par (k := k) (Pi.single a (1 : ZMod 2) : Bits n)
    simp only [dot_single] at this
    exact this
  have hprod : ∀ T : Finset (Fin n),
      (fun x : Bits n => (2 : ZMod (2 ^ k)) ^ (T.card - 1) * monoA T x) ∈ P k n := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simpa [monoA] using P_const (k := k) (n := n) 1
    | insert a s ha ih =>
      by_cases hs : s = ∅
      · subst hs
        simpa [monoA] using hbit a
      · have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
        have e : (fun x : Bits n => (2 : ZMod (2 ^ k)) ^ ((insert a s).card - 1) *
            monoA (insert a s) x) =
            (fun x => 2 * ((bitCast (x a) : ZMod (2 ^ k)) *
              ((2 : ZMod (2 ^ k)) ^ (s.card - 1) * monoA s x))) := by
          funext x
          rw [Finset.card_insert_of_notMem ha]
          unfold monoA
          rw [Finset.prod_insert ha]
          have : (2 : ZMod (2 ^ k)) ^ (s.card + 1 - 1) = 2 * 2 ^ (s.card - 1) := by
            rw [← pow_succ']
            congr 1
            omega
          rw [this]
          ring
        rw [e]
        exact P_mul (hbit a) ih
  rw [W, Submodule.span_le]
  rintro f (rfl | ⟨T, _, rfl⟩)
  · exact P_const 1
  · exact hprod T

/-! ### From membership to the explicit forms and back -/

theorem W_sub {k : ℕ} {f : Bits n → ZMod (2 ^ k)} (hf : f ∈ W k n) : IsWeightedPP k f := by
  induction hf using Submodule.span_induction with
  | mem f hf' =>
    rcases hf' with rfl | ⟨T, hT, rfl⟩
    · refine ⟨fun A => if A = ∅ then 1 else 0, fun y => ?_⟩
      simp only [if_true]
      rw [Finset.sum_eq_zero]
      · simp
      · intro A hA
        rw [Finset.mem_filter] at hA
        simp [hA.2.1]
    · have hT0 : T ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hT
      by_cases hTk : T.card ≤ k
      · refine ⟨fun A => if A = T then 1 else 0, fun y => ?_⟩
        have hmem : T ∈ Finset.univ.filter (fun A : Finset (Fin n) => A ≠ ∅ ∧ A.card ≤ k) := by
          simp [hT0, hTk]
        simp only [if_neg (Ne.symm hT0), zero_add]
        rw [Finset.sum_eq_single T]
        · simp
        · intro A _ hAT
          simp [hAT]
        · intro h; exact absurd hmem h
      · refine ⟨fun _ => 0, fun y => ?_⟩
        rw [two_pow_eq_zero (by omega)]
        simp
  | zero =>
    exact ⟨fun _ => 0, fun y => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c1, h1⟩ := hf
    obtain ⟨c2, h2⟩ := hg
    refine ⟨c1 + c2, fun y => ?_⟩
    simp only [Pi.add_apply, h1 y, h2 y, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | smul r f _ hf =>
    obtain ⟨c1, h1⟩ := hf
    refine ⟨r • c1, fun y => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, h1 y, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun A _ => ?_)
    ring

theorem mem_W {k : ℕ} {q : Bits n → ZMod (2 ^ k)} (hq : IsWeightedPP k q) : q ∈ W k n := by
  obtain ⟨c, hc⟩ := hq
  have e : q = (fun _ : Bits n => c ∅) +
      ∑ S ∈ Finset.univ.filter (fun A : Finset (Fin n) => A ≠ ∅ ∧ A.card ≤ k),
        c S • (fun y : Bits n => (2 : ZMod (2 ^ k)) ^ (S.card - 1) * monoA S y) := by
    funext y
    rw [hc]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl (fun S _ => ?_)
    ring
  rw [e]
  refine Submodule.add_mem _ (W_const _) (Submodule.sum_mem _ (fun S hS => ?_))
  have hS' : S ≠ ∅ := (Finset.mem_filter.mp hS).2.1
  exact Submodule.smul_mem _ _ (W_mono S (Finset.nonempty_iff_ne_empty.mpr hS'))

theorem P_sub {k : ℕ} {f : Bits n → ZMod (2 ^ k)} (hf : f ∈ P k n) : IsParityPP k f := by
  induction hf using Submodule.span_induction with
  | mem f hf' =>
    rcases hf' with rfl | ⟨u, rfl⟩
    · exact ⟨1, fun _ => 0, fun x => by simp⟩
    · by_cases hu : u = 0
      · subst hu
        exact ⟨0, fun _ => 0, fun x => by simp [dot_zero, bitCast]⟩
      · refine ⟨0, fun u' => if u' = u then 1 else 0, fun x => ?_⟩
        have hmem : u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0) := by simp [hu]
        rw [Finset.sum_eq_single u]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h; exact absurd hmem h
  | zero =>
    exact ⟨0, fun _ => 0, fun x => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a1, b1, h1⟩ := hf
    obtain ⟨a2, b2, h2⟩ := hg
    refine ⟨a1 + a2, b1 + b2, fun x => ?_⟩
    simp only [Pi.add_apply, h1 x, h2 x, add_mul, Finset.sum_add_distrib]
    ring
  | smul r f _ hf =>
    obtain ⟨a1, b1, h1⟩ := hf
    refine ⟨r * a1, r • b1, fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, h1 x, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun A _ => ?_)
    ring

theorem mem_P {k : ℕ} {q : Bits n → ZMod (2 ^ k)} (hq : IsParityPP k q) : q ∈ P k n := by
  obtain ⟨a₀, a, hc⟩ := hq
  have e : q = (fun _ : Bits n => a₀) +
      ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0),
        a u • (fun x : Bits n => (bitCast (dot u x) : ZMod (2 ^ k))) := by
    funext y
    rw [hc]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  exact Submodule.add_mem _ (P_const _)
    (Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _ (P_par u)))

theorem weighted_iff_parity {k : ℕ} (q : Bits n → ZMod (2 ^ k)) :
    IsWeightedPP k q ↔ IsParityPP k q :=
  ⟨fun h => P_sub (W_le_P (mem_W h)), fun h => W_sub (P_le_W (mem_P h))⟩


/-! ### Part (ii) -/

theorem part_two {k : ℕ} (A : Finset (Fin n)) (hA : A ≠ ∅) (hAk : A.card ≤ k)
    (c c' : ZMod (2 ^ k))
    (h : (c.val : ℤ) ≡ (c'.val : ℤ) [ZMOD (2 ^ (k - A.card + 1) : ℤ)]) :
    (2 : ZMod (2 ^ k)) ^ (A.card - 1) * c = (2 : ZMod (2 ^ k)) ^ (A.card - 1) * c' := by
  have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  have hd : (2 ^ (k - A.card + 1) : ℤ) ∣ (c'.val : ℤ) - c.val := Int.ModEq.dvd h
  have e1 : c = (((c.val : ℤ)) : ZMod (2 ^ k)) := by simp
  have e2 : c' = (((c'.val : ℤ)) : ZMod (2 ^ k)) := by simp
  have key : ((2 ^ (A.card - 1) * (c.val : ℤ) : ℤ) : ZMod (2 ^ k)) =
      ((2 ^ (A.card - 1) * (c'.val : ℤ) : ℤ) : ZMod (2 ^ k)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hp : ((2 ^ k : ℕ) : ℤ) = 2 ^ (A.card - 1) * 2 ^ (k - A.card + 1) := by
      push_cast
      rw [← pow_add]; congr 1; omega
    rw [hp, ← mul_sub]
    exact mul_dvd_mul_left _ hd
  push_cast at key
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at key

/-! ### Part (iii): third-order phase polynomials -/

theorem two_val_add (b b' : ZMod 4) :
    (2 : ZMod 8) * ((b + b').val : ZMod 8) = 2 * (b.val : ZMod 8) + 2 * (b'.val : ZMod 8) := by
  revert b b'; decide

theorem four_val_add (c c' : ZMod 2) :
    (4 : ZMod 8) * ((c + c').val : ZMod 8) = 4 * (c.val : ZMod 8) + 4 * (c'.val : ZMod 8) := by
  revert c c'; decide

theorem two_val_smul (r : ZMod 8) (b : ZMod 4) :
    (2 : ZMod 8) * (((r.val : ZMod 4) * b).val : ZMod 8) = r * (2 * (b.val : ZMod 8)) := by
  revert r b; decide

theorem four_val_smul (r : ZMod 8) (c : ZMod 2) :
    (4 : ZMod 8) * (((r.val : ZMod 2) * c).val : ZMod 8) = r * (4 * (c.val : ZMod 8)) := by
  revert r c; decide

/-- The quadratic part of Definition 2. -/
def S2 (b : Fin n → Fin n → ZMod 4) (x : Bits n) : ZMod 8 :=
  ∑ i, ∑ j, (if i < j then ((b i j).val : ZMod 8) * bitCast (x i) * bitCast (x j) else 0)

/-- The cubic part of Definition 2. -/
def S3 (c : Fin n → Fin n → Fin n → ZMod 2) (x : Bits n) : ZMod 8 :=
  ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then
    ((c i j l).val : ZMod 8) * bitCast (x i) * bitCast (x j) * bitCast (x l) else 0)

theorem third_iff (p : Bits n → ZMod 8) : IsThirdOrderPP p ↔
    ∃ (d : ZMod 8) (a : Fin n → ZMod 8) (b : Fin n → Fin n → ZMod 4)
      (c : Fin n → Fin n → Fin n → ZMod 2),
      ∀ x, p x = d + ∑ i, a i * bitCast (x i) + 2 * S2 b x + 4 * S3 c x := Iff.rfl

theorem S2_add (b b' : Fin n → Fin n → ZMod 4) (x : Bits n) :
    2 * S2 (b + b') x = 2 * S2 b x + 2 * S2 b' x := by
  unfold S2
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  split_ifs
  · simp only [Pi.add_apply]
    linear_combination (bitCast (x i) * bitCast (x j) : ZMod 8) * two_val_add (b i j) (b' i j)
  · simp

theorem S3_add (c c' : Fin n → Fin n → Fin n → ZMod 2) (x : Bits n) :
    4 * S3 (c + c') x = 4 * S3 c x + 4 * S3 c' x := by
  unfold S3
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => ?_)))
  split_ifs
  · simp only [Pi.add_apply]
    linear_combination (bitCast (x i) * bitCast (x j) * bitCast (x l) : ZMod 8) *
      four_val_add (c i j l) (c' i j l)
  · simp

theorem S2_smul (r : ZMod 8) (b : Fin n → Fin n → ZMod 4) (x : Bits n) :
    2 * S2 (fun i j => (r.val : ZMod 4) * b i j) x = r * (2 * S2 b x) := by
  unfold S2
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  split_ifs
  · linear_combination (bitCast (x i) * bitCast (x j) : ZMod 8) * two_val_smul r (b i j)
  · simp

theorem S3_smul (r : ZMod 8) (c : Fin n → Fin n → Fin n → ZMod 2) (x : Bits n) :
    4 * S3 (fun i j l => (r.val : ZMod 2) * c i j l) x = r * (4 * S3 c x) := by
  unfold S3
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => ?_)))
  split_ifs
  · linear_combination (bitCast (x i) * bitCast (x j) * bitCast (x l) : ZMod 8) *
      four_val_smul r (c i j l)
  · simp

theorem S2_zero (x : Bits n) : S2 (0 : Fin n → Fin n → ZMod 4) x = 0 := by
  simp [S2]

theorem S3_zero (x : Bits n) : S3 (0 : Fin n → Fin n → Fin n → ZMod 2) x = 0 := by
  simp [S3]

def T3 (n : ℕ) : Submodule (ZMod 8) (Bits n → ZMod 8) where
  carrier := {p | IsThirdOrderPP p}
  zero_mem' := by
    show IsThirdOrderPP _
    rw [third_iff]
    exact ⟨0, 0, 0, 0, fun x => by simp [S2_zero, S3_zero]⟩
  add_mem' := by
    intro p p' hp hp'
    show IsThirdOrderPP _
    have hp1 : IsThirdOrderPP p := hp
    have hp2 : IsThirdOrderPP p' := hp'
    rw [third_iff] at hp1 hp2 ⊢
    obtain ⟨d, a, b, c, h⟩ := hp1
    obtain ⟨d', a', b', c', h'⟩ := hp2
    refine ⟨d + d', a + a', b + b', c + c', fun x => ?_⟩
    rw [Pi.add_apply, h x, h' x, S2_add, S3_add]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  smul_mem' := by
    intro r p hp
    show IsThirdOrderPP _
    have hp1 : IsThirdOrderPP p := hp
    rw [third_iff] at hp1 ⊢
    obtain ⟨d, a, b, c, h⟩ := hp1
    refine ⟨r * d, fun i => r * a i, fun i j => (r.val : ZMod 4) * b i j,
      fun i j l => (r.val : ZMod 2) * c i j l, fun x => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, h x, S2_smul, S3_smul]
    simp only [Finset.mul_sum, mul_add]
    congr 2
    · congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring

theorem T3_bit (i : Fin n) : (fun x : Bits n => (bitCast (x i) : ZMod 8)) ∈ T3 n := by
  show IsThirdOrderPP _
  rw [third_iff]
  refine ⟨0, Pi.single i 1, 0, 0, fun x => ?_⟩
  rw [S2_zero, S3_zero, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem T3_quad_lt {i j : Fin n} (hij : i < j) :
    (fun x : Bits n => 2 * ((bitCast (x i) : ZMod 8) * bitCast (x j))) ∈ T3 n := by
  show IsThirdOrderPP _
  rw [third_iff]
  refine ⟨0, 0, fun i' j' => if i' = i ∧ j' = j then 1 else 0, 0, fun x => ?_⟩
  rw [S3_zero]
  have hS : S2 (fun i' j' => if i' = i ∧ j' = j then (1 : ZMod 4) else 0) x =
      (bitCast (x i) : ZMod 8) * bitCast (x j) := by
    unfold S2
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · have hc1 : (ZMod.cast (1 : ZMod 4) : ZMod 8) = 1 := by decide
        simp [hij, hc1]
      · intro j' _ hj'
        simp [hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'
      refine Finset.sum_eq_zero (fun j' _ => ?_)
      simp [hi']
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hS]
  simp

theorem T3_cub_lt {i j l : Fin n} (hij : i < j) (hjl : j < l) :
    (fun x : Bits n => 4 * ((bitCast (x i) : ZMod 8) * bitCast (x j) * bitCast (x l))) ∈ T3 n := by
  show IsThirdOrderPP _
  rw [third_iff]
  refine ⟨0, 0, 0, fun i' j' l' => if i' = i ∧ j' = j ∧ l' = l then 1 else 0, fun x => ?_⟩
  rw [S2_zero]
  have hS : S3 (fun i' j' l' => if i' = i ∧ j' = j ∧ l' = l then (1 : ZMod 2) else 0) x =
      (bitCast (x i) : ZMod 8) * bitCast (x j) * bitCast (x l) := by
    unfold S3
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single l]
        · have hc1 : (ZMod.cast (1 : ZMod 2) : ZMod 8) = 1 := by decide
          simp [hij, hjl, hc1]
        · intro l' _ hl'
          simp [hl']
        · intro h; exact absurd (Finset.mem_univ l) h
      · intro j' _ hj'
        refine Finset.sum_eq_zero (fun l' _ => ?_)
        simp [hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'
      refine Finset.sum_eq_zero (fun j' _ => Finset.sum_eq_zero (fun l' _ => ?_))
      simp [hi']
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hS]
  simp

theorem bitCast_mul_self {m : ℕ} (a : ZMod 2) :
    (bitCast a : ZMod m) * bitCast a = bitCast a := by
  rcases zmod2_cases a with rfl | rfl
  · simp [bitCast]
  · simp [bitCast, ZMod.val_one]

theorem T3_quad (i j : Fin n) :
    (fun x : Bits n => 2 * ((bitCast (x i) : ZMod 8) * bitCast (x j))) ∈ T3 n := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact T3_quad_lt h
  · have e : (fun x : Bits n => 2 * ((bitCast (x i) : ZMod 8) * bitCast (x i))) =
        (2 : ZMod 8) • (fun x : Bits n => (bitCast (x i) : ZMod 8)) := by
      funext x; simp [bitCast_mul_self]
    rw [e]; exact Submodule.smul_mem _ _ (T3_bit i)
  · have e : (fun x : Bits n => 2 * ((bitCast (x i) : ZMod 8) * bitCast (x j))) =
        (fun x : Bits n => 2 * ((bitCast (x j) : ZMod 8) * bitCast (x i))) := by
      funext x; ring
    rw [e]; exact T3_quad_lt h

theorem T3_cub (i j l : Fin n) :
    (fun x : Bits n => 4 * ((bitCast (x i) : ZMod 8) * bitCast (x j) * bitCast (x l))) ∈ T3 n := by
  -- coincident indices reduce to quadratic terms
  by_cases hij : i = j
  · subst hij
    have e : (fun x : Bits n => 4 * ((bitCast (x i) : ZMod 8) * bitCast (x i) * bitCast (x l))) =
        (2 : ZMod 8) • (fun x : Bits n => 2 * ((bitCast (x i) : ZMod 8) * bitCast (x l))) := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul, bitCast_mul_self]; ring
    rw [e]; exact Submodule.smul_mem _ _ (T3_quad i l)
  by_cases hjl : j = l
  · subst hjl
    have e : (fun x : Bits n => 4 * ((bitCast (x i) : ZMod 8) * bitCast (x j) * bitCast (x j))) =
        (2 : ZMod 8) • (fun x : Bits n => 2 * ((bitCast (x i) : ZMod 8) * bitCast (x j))) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc (bitCast (x i) : ZMod 8), bitCast_mul_self]; ring
    rw [e]; exact Submodule.smul_mem _ _ (T3_quad i j)
  by_cases hil : i = l
  · subst hil
    have e : (fun x : Bits n => 4 * ((bitCast (x i) : ZMod 8) * bitCast (x j) * bitCast (x i))) =
        (2 : ZMod 8) • (fun x : Bits n => 2 * ((bitCast (x i) : ZMod 8) * bitCast (x j))) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_right_comm (bitCast (x i) : ZMod 8), bitCast_mul_self]; ring
    rw [e]; exact Submodule.smul_mem _ _ (T3_quad i j)
  -- all distinct: sort
  have perm : ∀ a b c : Fin n,
      (fun x : Bits n => 4 * ((bitCast (x a) : ZMod 8) * bitCast (x b) * bitCast (x c))) ∈ T3 n →
      ∀ a' b' c' : Fin n,
      (∀ x : Bits n, (bitCast (x a) : ZMod 8) * bitCast (x b) * bitCast (x c) =
        (bitCast (x a') : ZMod 8) * bitCast (x b') * bitCast (x c')) →
      (fun x : Bits n => 4 * ((bitCast (x a') : ZMod 8) * bitCast (x b') * bitCast (x c'))) ∈
        T3 n := by
    intro a b c h a' b' c' he
    have e : (fun x : Bits n => 4 * ((bitCast (x a') : ZMod 8) * bitCast (x b') * bitCast (x c'))) =
        (fun x : Bits n => 4 * ((bitCast (x a) : ZMod 8) * bitCast (x b) * bitCast (x c))) := by
      funext x; rw [he x]
    rw [e]; exact h
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjl with h2 | h2 <;>
    rcases lt_or_gt_of_ne hil with h3 | h3
  · exact T3_cub_lt h1 h2
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · exact perm i l j (T3_cub_lt h3 h2) i j l (fun x => by ring)
  · exact perm l i j (T3_cub_lt h3 h1) i j l (fun x => by ring)
  · exact perm j i l (T3_cub_lt h1 h3) i j l (fun x => by ring)
  · exact perm j l i (T3_cub_lt h2 h3) i j l (fun x => by ring)
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)
  · exact perm l j i (T3_cub_lt h2 h1) i j l (fun x => by ring)

theorem W3_sub_T3 {f : Bits n → ZMod (2 ^ 3)} (hf : f ∈ W 3 n) : IsThirdOrderPP f := by
  have hle : ∀ g ∈ gensW 3 n, g ∈ T3 n := by
    rintro g (rfl | ⟨T, hT, rfl⟩)
    · have : (fun _ : Bits n => (1 : ZMod 8)) ∈ T3 n := by
        show IsThirdOrderPP _
        rw [third_iff]
        exact ⟨1, 0, 0, 0, fun x => by simp [S2_zero, S3_zero]⟩
      exact this
    · have hpos := hT.card_pos
      by_cases h4 : 4 ≤ T.card
      · have : (fun y : Bits n => (2 : ZMod (2 ^ 3)) ^ (T.card - 1) * monoA T y) = 0 := by
          funext y
          rw [two_pow_eq_zero (by omega)]
          simp
        rw [this]
        exact Submodule.zero_mem _
      · have hc : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
        rcases hc with hc | hc | hc
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
          have e : (fun y : Bits n => (2 : ZMod (2 ^ 3)) ^ (({a} : Finset (Fin n)).card - 1) *
              monoA {a} y) = (fun x : Bits n => (bitCast (x a) : ZMod 8)) := by
            funext y; simp [monoA]
          rw [e]; exact T3_bit a
        · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
          have e : (fun y : Bits n => (2 : ZMod (2 ^ 3)) ^ (({a, b} : Finset (Fin n)).card - 1) *
              monoA {a, b} y) =
              (fun x : Bits n => 2 * ((bitCast (x a) : ZMod 8) * bitCast (x b))) := by
            funext y
            rw [hc]
            simp only [monoA, Finset.prod_pair hab]
            norm_num
          rw [e]; exact T3_quad a b
        · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
          have e : (fun y : Bits n => (2 : ZMod (2 ^ 3)) ^ (({a, b, c} : Finset (Fin n)).card - 1) *
              monoA {a, b, c} y) =
              (fun x : Bits n => 4 * ((bitCast (x a) : ZMod 8) * bitCast (x b) * bitCast (x c))) := by
            funext y
            rw [hc]
            have hna : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
            simp only [monoA]
            rw [Finset.prod_insert hna, Finset.prod_pair hbc]
            norm_num
            ring
          rw [e]; exact T3_cub a b c
  have : W 3 n ≤ T3 n := (Submodule.span_le).mpr hle
  exact this hf

theorem W_add' {k : ℕ} {f g : Bits n → ZMod (2 ^ k)} (hf : (fun x => f x) ∈ W k n)
    (hg : (fun x => g x) ∈ W k n) : (fun x => f x + g x) ∈ W k n :=
  Submodule.add_mem _ hf hg

theorem W_sum' {k : ℕ} {ι : Type*} (s : Finset ι) {g : ι → Bits n → ZMod (2 ^ k)}
    (hg : ∀ i ∈ s, (fun x => g i x) ∈ W k n) : (fun x => ∑ i ∈ s, g i x) ∈ W k n := by
  have e : (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, (fun x => g i x) := by
    funext x; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ hg

theorem W_cmul {k : ℕ} (c : ZMod (2 ^ k)) {f : Bits n → ZMod (2 ^ k)}
    (hf : (fun x => f x) ∈ W k n) : (fun x => c * f x) ∈ W k n := by
  have e : (fun x => c * f x) = c • (fun x => f x) := by funext x; simp
  rw [e]; exact Submodule.smul_mem _ c hf

theorem W_ite {k : ℕ} (p : Prop) [Decidable p] {f : Bits n → ZMod (2 ^ k)}
    (hf : p → (fun x => f x) ∈ W k n) : (fun x => if p then f x else 0) ∈ W k n := by
  by_cases h : p
  · simp only [if_pos h]; exact hf h
  · simp only [if_neg h]; exact Submodule.zero_mem _

theorem T3_sub_W3 {q : Bits n → ZMod 8} (hq : IsThirdOrderPP q) : q ∈ W 3 n := by
  rw [third_iff] at hq
  obtain ⟨d, a, b, c, h⟩ := hq
  have e2 : ∀ x : Bits n, 2 * S2 b x = ∑ i, ∑ j, (if i < j then ((b i j).val : ZMod 8) *
      (2 * ((bitCast (x i) : ZMod 8) * bitCast (x j))) else 0) := by
    intro x
    unfold S2
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    split_ifs <;> ring
  have e3 : ∀ x : Bits n, 4 * S3 c x = ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then ((c i j l).val : ZMod 8) *
      (2 * ((bitCast (x i) : ZMod 8) * (2 * ((bitCast (x j) : ZMod 8) * bitCast (x l))))) else 0) := by
    intro x
    unfold S3
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun l _ => ?_)))
    split_ifs <;> ring
  have e : q = fun x => d + ∑ i, a i * bitCast (x i) +
      ∑ i, ∑ j, (if i < j then ((b i j).val : ZMod 8) *
        (2 * ((bitCast (x i) : ZMod 8) * bitCast (x j))) else 0) +
      ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then ((c i j l).val : ZMod 8) *
        (2 * ((bitCast (x i) : ZMod 8) * (2 * ((bitCast (x j) : ZMod 8) * bitCast (x l))))) else 0) := by
    funext x
    rw [h x, e2 x, e3 x]
  rw [e]
  refine W_add' (W_add' (W_add' (W_const _) ?_) ?_) ?_
  · exact W_sum' _ (fun i _ => W_cmul _ (W_bit i))
  · exact W_sum' _ (fun i _ => W_sum' _ (fun j _ => W_ite _ (fun _ =>
      W_cmul _ (W_mul (W_bit i) (W_bit j)))))
  · exact W_sum' _ (fun i _ => W_sum' _ (fun j _ => W_sum' _ (fun l _ => W_ite _ (fun _ =>
      W_cmul _ (W_mul (W_bit i) (W_mul (W_bit j) (W_bit l)))))))

theorem part_three (q : Bits n → ZMod 8) : IsPhasePolyK 3 q ↔ IsThirdOrderPP q :=
  ⟨fun h => W3_sub_T3 (mem_W h), fun h => W_sub (T3_sub_W3 h)⟩

end P2M_a7386f08

open DCPSim

theorem solution {n : ℕ} (k : ℕ) (hk : 1 ≤ k) :
    (∀ q : Bits n → ZMod (2 ^ k), IsWeightedPP k q ↔ IsParityPP k q) ∧
    (∀ A : Finset (Fin n), A ≠ ∅ → A.card ≤ k → ∀ c c' : ZMod (2 ^ k),
      (c.val : ℤ) ≡ (c'.val : ℤ) [ZMOD (2 ^ (k - A.card + 1) : ℤ)] →
        (2 : ZMod (2 ^ k)) ^ (A.card - 1) * c = (2 : ZMod (2 ^ k)) ^ (A.card - 1) * c') ∧
    (∀ q : Bits n → ZMod 8, IsPhasePolyK 3 q ↔ IsThirdOrderPP q) :=
  ⟨fun q => P2M_a7386f08.weighted_iff_parity q,
   fun A hA hAk c c' h => P2M_a7386f08.part_two A hA hAk c c' h,
   fun q => P2M_a7386f08.part_three q⟩
