-- Prove2me | solution 1 for DCPSim.theorem_A_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:44:10.471619+00:00
-- url     : https://prove2.me/submissions/9de57d9e-1c7e-4dd5-bc61-aaea65477944

import Mathlib
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly

namespace P2M_88098a85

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


/-! ### Derivatives -/

theorem dot_add_right (u x v : Bits n) : dot u (x + v) = dot u x + dot u v := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_add]

/-- Multiplying by `2^s` turns congruences modulo `2^m` into congruences modulo `2^(m+s)`. -/
theorem scale {m s k : ℕ} (h : m + s = k) {a b : ℤ}
    (hab : (a : ZMod (2 ^ m)) = (b : ZMod (2 ^ m))) :
    ((2 ^ s * a : ℤ) : ZMod (2 ^ k)) = ((2 ^ s * b : ℤ) : ZMod (2 ^ k)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab ⊢
  have hp : ((2 ^ k : ℕ) : ℤ) = 2 ^ s * ((2 ^ m : ℕ) : ℤ) := by
    push_cast
    rw [← pow_add]; congr 1; omega
  rw [hp, ← mul_sub]
  exact mul_dvd_mul_left _ hab

theorem val_cast_eq {m : ℕ} (z : ZMod (2 ^ m)) : (((z.val : ℤ)) : ZMod (2 ^ m)) = z := by
  simp

/-- `2^s ⋅ val(N mod 2^m) ≡ 2^s N (mod 2^(m+s))`. -/
theorem tau_intCast {m s k : ℕ} (h : m + s = k) (N : ℤ) :
    (2 : ZMod (2 ^ k)) ^ s * ((((N : ZMod (2 ^ m))).val : ℕ) : ZMod (2 ^ k)) =
      ((2 ^ s * N : ℤ) : ZMod (2 ^ k)) := by
  have := scale (s := s) h (a := (((N : ZMod (2 ^ m))).val : ℤ)) (b := N) (by rw [val_cast_eq])
  push_cast at this ⊢
  exact this

theorem tau_add {m : ℕ} (hm : 1 ≤ m) (z₁ z₂ : ZMod (2 ^ (m - 1))) :
    (2 : ZMod (2 ^ m)) * (((z₁ + z₂).val : ℕ) : ZMod (2 ^ m)) =
      2 * ((z₁.val : ℕ) : ZMod (2 ^ m)) + 2 * ((z₂.val : ℕ) : ZMod (2 ^ m)) := by
  have e : z₁ + z₂ = (((z₁.val + z₂.val : ℕ) : ℤ) : ZMod (2 ^ (m - 1))) := by
    push_cast; simp
  have := tau_intCast (s := 1) (show m - 1 + 1 = m by omega) ((z₁.val + z₂.val : ℕ) : ℤ)
  rw [← e, pow_one] at this
  rw [this]
  push_cast
  ring

theorem tau_smul {m : ℕ} (hm : 1 ≤ m) (c : ZMod (2 ^ m)) (z : ZMod (2 ^ (m - 1))) :
    (2 : ZMod (2 ^ m)) * ((((c.val : ZMod (2 ^ (m - 1))) * z).val : ℕ) : ZMod (2 ^ m)) =
      c * (2 * ((z.val : ℕ) : ZMod (2 ^ m))) := by
  have e : (c.val : ZMod (2 ^ (m - 1))) * z = (((c.val * z.val : ℕ) : ℤ) : ZMod (2 ^ (m - 1))) := by
    push_cast; simp
  have := tau_intCast (s := 1) (show m - 1 + 1 = m by omega) ((c.val * z.val : ℕ) : ℤ)
  rw [← e, pow_one] at this
  rw [this]
  push_cast
  rw [ZMod.natCast_zmod_val]
  ring

theorem tau_bit {m : ℕ} (hm : 1 ≤ m) (a b : ZMod 2) :
    (2 : ZMod (2 ^ m)) * ((((-((bitCast a : ZMod (2 ^ (m - 1))) * bitCast b)).val : ℕ)) :
      ZMod (2 ^ m)) = -(2 * ((bitCast a : ZMod (2 ^ m)) * bitCast b)) := by
  have e : -((bitCast a : ZMod (2 ^ (m - 1))) * bitCast b) =
      (((-((a.val * b.val : ℕ) : ℤ)) : ℤ) : ZMod (2 ^ (m - 1))) := by
    simp [bitCast]
  have := tau_intCast (s := 1) (show m - 1 + 1 = m by omega) (-((a.val * b.val : ℕ) : ℤ))
  rw [← e, pow_one] at this
  rw [this]
  simp [bitCast]

theorem deriv_P {m : ℕ} (hm : 1 ≤ m) (v : Bits n) {f : Bits n → ZMod (2 ^ m)} (hf : f ∈ P m n) :
    ∃ (r : ZMod (2 ^ m)) (g : Bits n → ZMod (2 ^ (m - 1))), g ∈ P (m - 1) n ∧
      ∀ x, dderiv v f x = r + 2 * ((g x).val : ZMod (2 ^ m)) := by
  induction hf using Submodule.span_induction with
  | mem f hf' =>
    rcases hf' with rfl | ⟨u, rfl⟩
    · exact ⟨0, 0, Submodule.zero_mem _, fun x => by simp [dderiv]⟩
    · refine ⟨bitCast (dot u v), fun x => -((bitCast (dot u x) : ZMod (2 ^ (m - 1))) *
        bitCast (dot u v)), ?_, fun x => ?_⟩
      · have e : (fun x => -((bitCast (dot u x) : ZMod (2 ^ (m - 1))) * bitCast (dot u v))) =
            (-(bitCast (dot u v) : ZMod (2 ^ (m - 1)))) •
              (fun x : Bits n => (bitCast (dot u x) : ZMod (2 ^ (m - 1)))) := by
          funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact Submodule.smul_mem _ _ (P_par u)
      · simp only [dderiv]
        rw [tau_bit hm, dot_add_right, bitCast_add]
        ring
  | zero =>
    exact ⟨0, 0, Submodule.zero_mem _, fun x => by simp [dderiv]⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨r₁, g₁, hg₁, e₁⟩ := h₁
    obtain ⟨r₂, g₂, hg₂, e₂⟩ := h₂
    refine ⟨r₁ + r₂, g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, fun x => ?_⟩
    have h1 := e₁ x
    have h2 := e₂ x
    simp only [dderiv] at h1 h2 ⊢
    simp only [Pi.add_apply]
    rw [tau_add hm]
    linear_combination h1 + h2
  | smul c f _ h =>
    obtain ⟨r, g, hg, e⟩ := h
    refine ⟨c * r, (c.val : ZMod (2 ^ (m - 1))) • g, Submodule.smul_mem _ _ hg, fun x => ?_⟩
    have h1 := e x
    simp only [dderiv] at h1 ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [tau_smul hm]
    linear_combination c * h1

theorem deriv_W {m : ℕ} (hm : 1 ≤ m) (v : Bits n) {f : Bits n → ZMod (2 ^ m)}
    (hf : IsWeightedPP m f) :
    ∃ (r : ZMod (2 ^ m)) (g : Bits n → ZMod (2 ^ (m - 1))), IsWeightedPP (m - 1) g ∧
      ∀ x, dderiv v f x = r + 2 * ((g x).val : ZMod (2 ^ m)) := by
  obtain ⟨r, g, hg, h⟩ := deriv_P hm v (W_le_P (mem_W hf))
  exact ⟨r, g, W_sub (P_le_W hg), h⟩

theorem iter {k : ℕ} (q : Bits n → ZMod (2 ^ k)) (hq : IsWeightedPP k q) :
    ∀ vs : List (Bits n), vs.length ≤ k →
      ∃ (r : ZMod (2 ^ k)) (p : Bits n → ZMod (2 ^ (k - vs.length))),
        IsWeightedPP (k - vs.length) p ∧
          ∀ x, iterDeriv vs q x = r + 2 ^ vs.length * ((p x).val : ZMod (2 ^ k)) := by
  intro vs
  induction vs with
  | nil =>
    intro _
    refine ⟨0, q, hq, fun x => ?_⟩
    show q x = 0 + 2 ^ 0 * (((q x).val : ℕ) : ZMod (2 ^ k))
    simp
  | cons v vs ih =>
    intro hlen
    rw [List.length_cons] at hlen
    obtain ⟨r, p, hp, hpx⟩ := ih (by omega)
    obtain ⟨r', g, hg, hgx⟩ := deriv_W (m := k - vs.length) (by omega) v hp
    rw [List.length_cons, Nat.sub_add_eq]
    refine ⟨2 ^ vs.length * ((r'.val : ℕ) : ZMod (2 ^ k)), g, hg, fun x => ?_⟩
    have h1 : iterDeriv (v :: vs) q x = iterDeriv vs q (x + v) - iterDeriv vs q x := rfl
    rw [h1, hpx (x + v), hpx x]
    have h2 := hgx x
    simp only [dderiv] at h2
    -- transfer `h2` to integers modulo `2^(k - vs.length)`
    have h3 : ((((p (x + v)).val : ℤ) - (p x).val : ℤ) : ZMod (2 ^ (k - vs.length))) =
        (((r'.val : ℤ) + 2 * (g x).val : ℤ) : ZMod (2 ^ (k - vs.length))) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact h2
    have h4 := scale (s := vs.length) (show k - vs.length + vs.length = k by omega) h3
    push_cast at h4
    rw [pow_succ]
    linear_combination h4

end P2M_88098a85

open DCPSim

theorem solution {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (q : Bits n → ZMod (2 ^ k))
    (hq : IsPhasePolyK k q) :
    (∀ v : Bits n, ∃ (r : ZMod (2 ^ k)) (qv : Bits n → ZMod (2 ^ (k - 1))),
      IsPhasePolyK (k - 1) qv ∧ ∀ x, dderiv v q x = r + 2 * ((qv x).val : ZMod (2 ^ k))) ∧
    (∀ s : ℕ, 1 ≤ s → s < k → ∀ vs : List (Bits n), vs.length = s →
      ∃ (r : ZMod (2 ^ k)) (p : Bits n → ZMod (2 ^ (k - s))),
        IsPhasePolyK (k - s) p ∧ ∀ x, iterDeriv vs q x = r + 2 ^ s * ((p x).val : ZMod (2 ^ k))) ∧
    (∀ vs : List (Bits n), vs.length = k → ∃ r : ZMod (2 ^ k), ∀ x, iterDeriv vs q x = r) := by
  refine ⟨fun v => P2M_88098a85.deriv_W (by omega) v hq, ?_, ?_⟩
  · intro s _ hsk vs hvs
    subst hvs
    exact P2M_88098a85.iter q hq vs hsk.le
  · intro vs hvs
    obtain ⟨r, p, _, hpx⟩ := P2M_88098a85.iter q hq vs hvs.le
    refine ⟨r, fun x => ?_⟩
    have h1 : 2 ^ (k - vs.length) = 1 := by rw [hvs, Nat.sub_self, pow_zero]
    have hlt : (p x).val < 1 := calc
      (p x).val < 2 ^ (k - vs.length) := ZMod.val_lt _
      _ = 1 := h1
    have h0 : (p x).val = 0 := by omega
    rw [hpx x, h0]
    simp
