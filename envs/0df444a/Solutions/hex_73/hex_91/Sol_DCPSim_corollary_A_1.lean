-- Prove2me | solution 1 for DCPSim.corollary_A_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:54:42.365527+00:00
-- url     : https://prove2.me/submissions/838f1379-d11a-4db2-90ee-faf7322c09e5

import Mathlib
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly

namespace P2M_7391cdf4

open DCPSim

theorem bitCast_eq {k : ℕ} (a : ZMod 2) : (bitCast a : ZMod (2 ^ k)) = if a = 1 then 1 else 0 := by
  have h2 : a = 0 ∨ a = 1 := by revert a; decide
  rcases h2 with rfl | rfl
  · simp [bitCast]
  · simp [bitCast, ZMod.val_one]

theorem bitCast_add {k : ℕ} (a c : ZMod 2) : (bitCast (a + c) : ZMod (2 ^ k)) =
    bitCast a + bitCast c - 2 * (bitCast a * bitCast c) := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 c with rfl | rfl <;> simp [bitCast_eq, h11]; ring

theorem monoA_eq {k m : ℕ} (T : Finset (Fin m)) (y : Bits m) :
    (monoA T y : ZMod (2 ^ k)) = if ∀ i ∈ T, y i = 1 then 1 else 0 := by
  unfold monoA
  simp only [bitCast_eq]
  rw [Finset.prod_boole]
  split_ifs <;> rfl

theorem monoA_mul {k m : ℕ} (S T : Finset (Fin m)) (y : Bits m) :
    (monoA S y : ZMod (2 ^ k)) * monoA T y = monoA (S ∪ T) y := by
  rw [monoA_eq, monoA_eq, monoA_eq]
  have hu : (∀ i ∈ S ∪ T, y i = 1) ↔ (∀ i ∈ S, y i = 1) ∧ (∀ i ∈ T, y i = 1) := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (Finset.mem_union_left _ hi), fun i hi => h i (Finset.mem_union_right _ hi)⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact h1 i hi
      · exact h2 i hi
  by_cases hS : ∀ i ∈ S, y i = 1 <;> by_cases hT : ∀ i ∈ T, y i = 1
  · rw [if_pos hS, if_pos hT, if_pos (hu.mpr ⟨hS, hT⟩), mul_one]
  · rw [if_pos hS, if_neg hT, if_neg (fun h => hT (hu.mp h).2), mul_zero]
  · rw [if_neg hS, if_neg (fun h => hS (hu.mp h).1), zero_mul]
  · rw [if_neg hS, if_neg (fun h => hS (hu.mp h).1), zero_mul]

def gens (k m : ℕ) : Set (Bits m → ZMod (2 ^ k)) :=
  insert (fun _ => 1) {f | ∃ T : Finset (Fin m), T.Nonempty ∧
    f = fun y => (2 : ZMod (2 ^ k)) ^ (T.card - 1) * monoA T y}

def W (k m : ℕ) : Submodule (ZMod (2 ^ k)) (Bits m → ZMod (2 ^ k)) := Submodule.span _ (gens k m)

theorem const_mem {k m : ℕ} (r : ZMod (2 ^ k)) : (fun _ : Bits m => r) ∈ W k m := by
  have h1 : (fun _ : Bits m => (1 : ZMod (2 ^ k))) ∈ W k m :=
    Submodule.subset_span (Set.mem_insert _ _)
  have : (fun _ : Bits m => r) = r • (fun _ : Bits m => (1 : ZMod (2 ^ k))) := by
    funext y; simp
  rw [this]
  exact Submodule.smul_mem _ r h1

theorem mono_mem {k m : ℕ} (T : Finset (Fin m)) (hT : T.Nonempty) :
    (fun y : Bits m => (2 : ZMod (2 ^ k)) ^ (T.card - 1) * monoA T y) ∈ W k m :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨T, hT, rfl⟩)

theorem bit_mem {k m : ℕ} (j : Fin m) : (fun y : Bits m => (bitCast (y j) : ZMod (2 ^ k))) ∈ W k m := by
  have := mono_mem (k := k) {j} (Finset.singleton_nonempty j)
  have e : (fun y : Bits m => (2 : ZMod (2 ^ k)) ^ (({j} : Finset (Fin m)).card - 1) * monoA {j} y) =
      (fun y : Bits m => (bitCast (y j) : ZMod (2 ^ k))) := by
    funext y
    simp [monoA]
  rwa [e] at this

theorem gen_mul {k m : ℕ} {f g : Bits m → ZMod (2 ^ k)} (hf : f ∈ gens k m) (hg : g ∈ gens k m) :
    (fun y => 2 * (f y * g y)) ∈ W k m := by
  have hfW : f ∈ W k m := Submodule.subset_span hf
  have hgW : g ∈ W k m := Submodule.subset_span hg
  rcases hf with rfl | ⟨S, hS, rfl⟩
  · have : (fun y => 2 * ((fun _ : Bits m => (1 : ZMod (2 ^ k))) y * g y)) = (2 : ZMod (2 ^ k)) • g := by
      funext y; simp
    rw [this]; exact Submodule.smul_mem _ _ hgW
  · rcases hg with rfl | ⟨T, hT, rfl⟩
    · have : (fun y => 2 * ((fun y => (2 : ZMod (2 ^ k)) ^ (S.card - 1) * monoA S y) y *
          (fun _ : Bits m => (1 : ZMod (2 ^ k))) y)) =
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
        have e : (2 : ZMod (2 ^ k)) * ((2 : ZMod (2 ^ k)) ^ (S.card - 1) * (2 : ZMod (2 ^ k)) ^ (T.card - 1)) =
            (2 : ZMod (2 ^ k)) ^ (S.card + T.card - (S ∪ T).card) * (2 : ZMod (2 ^ k)) ^ ((S ∪ T).card - 1) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
          congr 1
          omega
        linear_combination (monoA S y * monoA T y : ZMod (2 ^ k)) * e
      rw [this]
      exact Submodule.smul_mem _ _ (mono_mem _ hu)

theorem mul_mem {k m : ℕ} {f g : Bits m → ZMod (2 ^ k)} (hf : f ∈ W k m) (hg : g ∈ W k m) :
    (fun y => 2 * (f y * g y)) ∈ W k m := by
  have key : ∀ g ∈ gens k m, ∀ f ∈ W k m, (fun y => 2 * (f y * g y)) ∈ W k m := by
    intro g hg f hf
    induction hf using Submodule.span_induction with
    | mem f hf' => exact gen_mul hf' hg
    | zero =>
      have : (fun y => 2 * ((0 : Bits m → ZMod (2 ^ k)) y * g y)) = 0 := by funext y; simp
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
    have : (fun y => 2 * (f y * (0 : Bits m → ZMod (2 ^ k)) y)) = 0 := by funext y; simp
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

theorem two_pow_eq_zero {k j : ℕ} (h : k ≤ j) : (2 : ZMod (2 ^ k)) ^ j = 0 := by
  have : (2 : ZMod (2 ^ k)) ^ k = 0 := by
    have := ZMod.natCast_self (2 ^ k)
    push_cast at this
    exact this
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, this, zero_mul]

theorem W_sub {k m : ℕ} {f : Bits m → ZMod (2 ^ k)} (hf : f ∈ W k m) :
    ∃ c : Finset (Fin m) → ZMod (2 ^ k), ∀ y, f y = c ∅ +
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A ≠ ∅ ∧ A.card ≤ k),
        (2 : ZMod (2 ^ k)) ^ (A.card - 1) * c A * monoA A y := by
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
        have hmem : T ∈ Finset.univ.filter (fun A : Finset (Fin m) => A ≠ ∅ ∧ A.card ≤ k) := by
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

end P2M_7391cdf4

open DCPSim

/-- arXiv:2610.06811v1, Corollary A.1, p. 24 (affine pullback). If `q : 𝔽₂ⁿ → ℤ_{2^k}` is a
`k`th-order phase polynomial and `ϕ(y) = Ay ⊕ b` is an affine map `𝔽₂^m → 𝔽₂ⁿ`, then `q ∘ ϕ` is a
`k`th-order phase polynomial on `𝔽₂^m`. -/
theorem solution {n m : ℕ} (k : ℕ) (hk : 1 ≤ k) (q : Bits n → ZMod (2 ^ k))
    (hq : IsPhasePolyK k q) (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Bits n) :
    IsPhasePolyK k (fun y : Bits m => q (A.mulVec y + b)) := by
  obtain ⟨c, hc⟩ := hq
  -- each output bit of the affine map lies in W
  have hrow : ∀ (i : Fin n) (s : Finset (Fin m)),
      (fun y : Bits m => (bitCast (∑ j ∈ s, A i j * y j + b i) : ZMod (2 ^ k))) ∈ P2M_7391cdf4.W k m := by
    intro i s
    induction s using Finset.induction_on with
    | empty =>
      simpa using P2M_7391cdf4.const_mem (k := k) (m := m) (bitCast (b i))
    | insert j s hj ih =>
      have hu : (fun y : Bits m => (bitCast (A i j * y j) : ZMod (2 ^ k))) ∈ P2M_7391cdf4.W k m := by
        have h2 : A i j = 0 ∨ A i j = 1 := by
          have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          exact this _
        rcases h2 with h | h
        · have : (fun y : Bits m => (bitCast (A i j * y j) : ZMod (2 ^ k))) = 0 := by
            funext y; simp [h, bitCast]
          rw [this]; exact Submodule.zero_mem _
        · simp only [h, one_mul]
          exact P2M_7391cdf4.bit_mem j
      have e : (fun y : Bits m => (bitCast (∑ j' ∈ insert j s, A i j' * y j' + b i) : ZMod (2 ^ k))) =
          (fun y : Bits m => (bitCast (A i j * y j) : ZMod (2 ^ k))) +
          (fun y : Bits m => (bitCast (∑ j' ∈ s, A i j' * y j' + b i) : ZMod (2 ^ k))) -
          (fun y => 2 * ((bitCast (A i j * y j) : ZMod (2 ^ k)) *
            (bitCast (∑ j' ∈ s, A i j' * y j' + b i) : ZMod (2 ^ k)))) := by
        funext y
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [Finset.sum_insert hj, add_assoc, P2M_7391cdf4.bitCast_add]
      rw [e]
      exact Submodule.sub_mem _ (Submodule.add_mem _ hu ih) (P2M_7391cdf4.mul_mem hu ih)
  have hl : ∀ i : Fin n, (fun y : Bits m => (bitCast ((A.mulVec y + b) i) : ZMod (2 ^ k))) ∈
      P2M_7391cdf4.W k m := by
    intro i
    have e : (fun y : Bits m => (bitCast ((A.mulVec y + b) i) : ZMod (2 ^ k))) =
        (fun y : Bits m => (bitCast (∑ j ∈ Finset.univ, A i j * y j + b i) : ZMod (2 ^ k))) := by
      funext y
      simp [Matrix.mulVec, dotProduct]
    rw [e]
    exact hrow i Finset.univ
  -- products of output bits, weighted by 2^(|S|-1)
  have hprod : ∀ S : Finset (Fin n), (fun y : Bits m => (2 : ZMod (2 ^ k)) ^ (S.card - 1) *
      ∏ i ∈ S, (bitCast ((A.mulVec y + b) i) : ZMod (2 ^ k))) ∈ P2M_7391cdf4.W k m := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using P2M_7391cdf4.const_mem (k := k) (m := m) 1
    | insert a s ha ih =>
      by_cases hs : s = ∅
      · subst hs
        simpa using hl a
      · have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
        have e : (fun y : Bits m => (2 : ZMod (2 ^ k)) ^ ((insert a s).card - 1) *
            ∏ i ∈ insert a s, (bitCast ((A.mulVec y + b) i) : ZMod (2 ^ k))) =
            (fun y => 2 * ((bitCast ((A.mulVec y + b) a) : ZMod (2 ^ k)) *
              ((2 : ZMod (2 ^ k)) ^ (s.card - 1) *
                ∏ i ∈ s, (bitCast ((A.mulVec y + b) i) : ZMod (2 ^ k))))) := by
          funext y
          rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
          have : (2 : ZMod (2 ^ k)) ^ (s.card + 1 - 1) = 2 * 2 ^ (s.card - 1) := by
            rw [← pow_succ']
            congr 1
            omega
          rw [this]
          ring
        rw [e]
        exact P2M_7391cdf4.mul_mem (hl a) ih
  have hW : (fun y : Bits m => q (A.mulVec y + b)) ∈ P2M_7391cdf4.W k m := by
    have e : (fun y : Bits m => q (A.mulVec y + b)) =
        (fun _ : Bits m => c ∅) + ∑ S ∈ Finset.univ.filter (fun A : Finset (Fin n) => A ≠ ∅ ∧ A.card ≤ k),
          c S • (fun y : Bits m => (2 : ZMod (2 ^ k)) ^ (S.card - 1) *
            ∏ i ∈ S, (bitCast ((A.mulVec y + b) i) : ZMod (2 ^ k))) := by
      funext y
      rw [hc]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monoA]
      congr 1
      refine Finset.sum_congr rfl (fun S _ => ?_)
      ring
    rw [e]
    refine Submodule.add_mem _ (P2M_7391cdf4.const_mem _) (Submodule.sum_mem _ (fun S _ => ?_))
    exact Submodule.smul_mem _ _ (hprod S)
  exact P2M_7391cdf4.W_sub hW
