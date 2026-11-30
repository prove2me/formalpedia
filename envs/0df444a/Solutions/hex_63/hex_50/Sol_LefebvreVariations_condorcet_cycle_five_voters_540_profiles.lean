-- Prove2me | solution 1 for LefebvreVariations.condorcet_cycle_five_voters_540_profiles
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:11:44.370273+00:00
-- url     : https://prove2.me/submissions/833e1476-668d-4ab8-a3e9-9343d5ffc488

import Mathlib

/-- The six permutations of `Fin 3`, listed explicitly. -/
def perm6 : Fin 6 → Equiv.Perm (Fin 3) :=
  ![⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩,
    ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩,
    ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩,
    ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
    ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩,
    ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩]

theorem perm6_injective : Function.Injective perm6 := by
  intro i j h
  have key : ∀ i j : Fin 6, (perm6 i 0 = perm6 j 0 ∧ perm6 i 1 = perm6 j 1) → i = j := by
    decide
  exact key i j ⟨by rw [h], by rw [h]⟩

theorem perm6_bijective : Function.Bijective perm6 := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨perm6_injective, by simp [Fintype.card_perm]; rfl⟩

noncomputable def perm6Equiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective perm6 perm6_bijective

/-- Bit `9 * j + 3 * a + b` of this mask is set iff ranking code `j` puts `a` above `b`. -/
def ind (a b j : Nat) : Nat := (7044047293189158 >>> (9 * j + 3 * a + b)) % 2

theorem ind_spec : ∀ (j : Fin 6) (a b : Fin 3),
    (if perm6 j a < perm6 j b then 1 else 0) = ind a b j := by
  decide

theorem ind_self : ∀ (a : Fin 3) (j : Fin 6), ind a a j = 0 := by
  decide

/-- Number of voters ranking `a` above `b` in the profile with base-6 code `k`. -/
def S (a b k : Nat) : Nat :=
  ind a b (k / 6 ^ 0 % 6) + ind a b (k / 6 ^ 1 % 6) + ind a b (k / 6 ^ 2 % 6) +
    ind a b (k / 6 ^ 3 % 6) + ind a b (k / 6 ^ 4 % 6)

def B (k : Nat) : Bool :=
  (decide (3 ≤ S 0 1 k) && decide (3 ≤ S 1 2 k) && decide (3 ≤ S 2 0 k)) ||
    (decide (3 ≤ S 0 2 k) && decide (3 ≤ S 2 1 k) && decide (3 ≤ S 1 0 k))

def cnt : Nat → Nat
  | 0 => 0
  | n + 1 => cnt n + if B n then 1 else 0

theorem cnt_val : cnt 7776 = 540 := by decide +kernel

theorem cnt_eq (n : Nat) : (∑ i ∈ Finset.range n, if B i then 1 else 0) = cnt n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih]; rfl

def Cyc (p : Fin 5 → Equiv.Perm (Fin 3)) : Prop :=
  ∃ a b c : Fin 3,
    3 ≤ (Finset.univ.filter (fun v : Fin 5 => p v a < p v b)).card ∧
    3 ≤ (Finset.univ.filter (fun v : Fin 5 => p v b < p v c)).card ∧
    3 ≤ (Finset.univ.filter (fun v : Fin 5 => p v c < p v a)).card

instance : DecidablePred Cyc := fun p => by unfold Cyc; infer_instance

theorem card_pair (k : Fin (6 ^ 5)) (a b : Fin 3) :
    (Finset.univ.filter (fun v : Fin 5 =>
      perm6 (finFunctionFinEquiv.symm k v) a < perm6 (finFunctionFinEquiv.symm k v) b)).card =
      S a b k := by
  rw [Finset.card_filter, Fin.sum_univ_five]
  simp only [ind_spec, finFunctionFinEquiv_symm_apply_val]
  rfl

theorem S_self (a : Fin 3) (k : Nat) : S a a k = 0 := by
  have h : ∀ n : Nat, ind a a (n % 6) = 0 := fun n => ind_self a ⟨n % 6, Nat.mod_lt _ (by omega)⟩
  simp [S, h]

theorem cyc_iff (k : Fin (6 ^ 5)) :
    Cyc (fun v => perm6 (finFunctionFinEquiv.symm k v)) ↔ B k = true := by
  unfold Cyc B
  simp only [card_pair]
  constructor
  · rintro ⟨a, b, c, h1, h2, h3⟩
    have e0 : S 0 0 k = 0 := S_self 0 k
    have e1 : S 1 1 k = 0 := S_self 1 k
    have e2 : S 2 2 k = 0 := S_self 2 k
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨0, 1, 2, h1, h2, h3⟩
    · exact ⟨0, 2, 1, h1, h2, h3⟩

theorem solution :
    (Finset.univ.filter (fun p : Fin 5 → Equiv.Perm (Fin 3) =>
      ∃ a b c : Fin 3,
        3 ≤ (Finset.univ.filter (fun v : Fin 5 => p v a < p v b)).card ∧
        3 ≤ (Finset.univ.filter (fun v : Fin 5 => p v b < p v c)).card ∧
        3 ≤ (Finset.univ.filter (fun v : Fin 5 => p v c < p v a)).card)).card = 540 := by
  let e : Fin (6 ^ 5) ≃ (Fin 5 → Equiv.Perm (Fin 3)) :=
    finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) perm6Equiv)
  change (Finset.univ.filter Cyc).card = 540
  rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
  have hfilt : Finset.univ.filter (Cyc ∘ e.toEmbedding) =
      Finset.univ.filter (fun k : Fin (6 ^ 5) => B k = true) :=
    Finset.filter_congr fun k _ => cyc_iff k
  rw [hfilt, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if B i = true then 1 else 0), cnt_eq]
  exact cnt_val
