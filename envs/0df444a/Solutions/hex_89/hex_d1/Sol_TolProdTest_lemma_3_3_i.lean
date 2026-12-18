-- Prove2me | solution 1 for TolProdTest.lemma_3_3_i
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:01:22.216559+00:00
-- url     : https://prove2.me/submissions/3fc72085-60c0-47b5-9682-1028faf28d40

import Mathlib
import Definitions.hex_32.hex_a2.Def_TolProdTest_fprod
import Definitions.hex_ae.hex_d6.Def_TolProdTest_lambdaCc

set_option autoImplicit false
open Matrix
open scoped ComplexOrder

namespace LQC

variable {q : ℕ}

def oddS {m : ℕ} (f : Fin m → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun c => Odd (Finset.univ.filter fun i => f i = c).card

def usedS {m : ℕ} (f : Fin m → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun c => ∃ i, f i = c

def nxt (O : Finset (Fin q)) (a : Fin q) : Finset (Fin q) :=
  if a ∈ O then O.erase a else insert a O

lemma fib_cons {m : ℕ} (a : Fin q) (g : Fin m → Fin q) (c : Fin q) :
    (Finset.univ.filter fun i => (Fin.cons a g : Fin (m+1) → Fin q) i = c).card =
      (Finset.univ.filter fun i => g i = c).card + (if a = c then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma oddS_cons {m : ℕ} (a : Fin q) (g : Fin m → Fin q) :
    oddS (Fin.cons a g : Fin (m+1) → Fin q) = nxt (oddS g) a := by
  ext c
  simp only [oddS, nxt, Finset.mem_filter, Finset.mem_univ, true_and, fib_cons]
  by_cases hca : c = a
  · subst hca
    by_cases h : Odd (Finset.univ.filter fun i => g i = c).card
    · simp [h, Nat.odd_add_one]
    · simp [h, Nat.odd_add_one]
  · have hac : ¬ a = c := fun h => hca h.symm
    split_ifs with h <;> simp [hac, hca, Finset.mem_erase, Finset.mem_insert, h]

lemma usedS_cons {m : ℕ} (a : Fin q) (g : Fin m → Fin q) :
    usedS (Fin.cons a g : Fin (m+1) → Fin q) = insert a (usedS g) := by
  ext c
  simp only [usedS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h

lemma oddS_sub {m : ℕ} (g : Fin m → Fin q) : oddS g ⊆ usedS g := by
  intro c hc
  simp only [oddS, usedS, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  by_contra h
  push_neg at h
  have : (Finset.univ.filter fun i => g i = c) = ∅ := by
    ext i; simp [h i]
  rw [this] at hc
  simp at hc

lemma usedS_card_le {m : ℕ} (g : Fin m → Fin q) : (usedS g).card ≤ q := by
  calc (usedS g).card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ _
    _ = q := by simp

lemma usedS_card_le' {m : ℕ} (g : Fin m → Fin q) : (usedS g).card ≤ m := by
  have : usedS g = Finset.univ.image g := by
    ext c; simp [usedS]
  rw [this]
  calc (Finset.univ.image g).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := by simp

lemma sum_cons {m : ℕ} {M : Type} [AddCommMonoid M] (F : (Fin (m+1) → Fin q) → M) :
    ∑ f, F f = ∑ a, ∑ g : Fin m → Fin q, F (Fin.cons a g) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin q) _ _ (fun p => rfl)).symm

lemma card_nxt (O : Finset (Fin q)) (a : Fin q) :
    (nxt O a).card = if a ∈ O then O.card - 1 else O.card + 1 := by
  unfold nxt
  split_ifs with h
  · exact Finset.card_erase_of_mem h
  · exact Finset.card_insert_of_notMem h

lemma cnt (O : Finset (Fin q)) (w : ℕ) :
    (∑ a, if (nxt O a).card = w then 1 else 0) =
      (if O.card = w + 1 then w + 1 else 0) + (if O.card + 1 = w then q - O.card else 0) := by
  simp only [card_nxt]
  have h1 : ∀ a : Fin q, (if (if a ∈ O then O.card - 1 else O.card + 1) = w then 1 else 0) =
      (if a ∈ O then (if O.card - 1 = w then 1 else 0) else (if O.card + 1 = w then 1 else 0)) := by
    intro a; split_ifs <;> simp_all
  simp only [h1]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hc : (Finset.univ.filter fun a => a ∉ O).card = q - O.card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp [Finset.filter_mem_eq_inter]
  rw [hc]
  have hO : (Finset.univ.filter fun a => a ∈ O) = O := by ext; simp
  rw [hO]
  by_cases h0 : O.card = 0
  · simp [h0]
  · congr 1
    split_ifs <;> omega

def NN (q m w : ℕ) : ℕ := ∑ f : Fin m → Fin q, if (oddS f).card = w then 1 else 0

def YY (q m w : ℕ) : ℕ := ∑ f : Fin m → Fin q, if (oddS f).card = w then (usedS f).card else 0

lemma NN_succ (m w : ℕ) :
    NN q (m+1) w = (w+1) * NN q m (w+1) +
      (if 1 ≤ w then (q + 1 - w) * NN q m (w - 1) else 0) := by
  unfold NN
  rw [sum_cons, Finset.sum_comm]
  simp only [oddS_cons, cnt, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun g _ => ?_)
    split_ifs <;> simp
  · split_ifs with hw
    · refine Finset.sum_congr rfl (fun g _ => ?_)
      split_ifs with h1 h2 h2 <;> first | omega | simp
    · refine Finset.sum_eq_zero (fun g _ => ?_)
      split_ifs <;> omega


lemma cntY0 (O U : Finset (Fin q)) (hOU : O ⊆ U) :
    (∑ a, if (nxt O a).card = 0 then (insert a U).card else 0) =
      if O.card = 1 then U.card else 0 := by
  have h1 : ∀ a : Fin q, (if (nxt O a).card = 0 then (insert a U).card else 0) =
      U.card * (if (nxt O a).card = 0 then 1 else 0) := by
    intro a
    rw [card_nxt]
    by_cases ha : a ∈ O
    · rw [Finset.insert_eq_of_mem (hOU ha)]; split_ifs <;> simp_all
    · simp [ha]
  simp only [h1, ← Finset.mul_sum, cnt]
  split_ifs <;> simp_all <;> omega

lemma cntY1 (O U : Finset (Fin q)) (hOU : O ⊆ U) :
    (∑ a, if (nxt O a).card = 1 then (insert a U).card else 0) ≤
      (if O.card = 2 then 2 * U.card else 0) + (if O.card = 0 then (q - 1) * U.card + q else 0) := by
  by_cases h0 : O.card = 0
  · have hO : O = ∅ := Finset.card_eq_zero.mp h0
    subst hO
    have e1 : ∀ a : Fin q, (if (nxt ∅ a).card = 1 then (insert a U).card else 0) =
        U.card + (if a ∈ U then 0 else 1) := by
      intro a
      have : (nxt (∅ : Finset (Fin q)) a).card = 1 := by simp [nxt]
      rw [if_pos this]
      by_cases ha : a ∈ U
      · simp [ha, Finset.insert_eq_of_mem ha]
      · simp [ha, Finset.card_insert_of_notMem ha]
    rw [Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite, Finset.sum_const_zero,
      Finset.sum_const, smul_eq_mul, mul_one, zero_add]
    have hc : (Finset.univ.filter fun a => a ∉ U).card = q - U.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp [Finset.filter_mem_eq_inter]
    rw [hc]
    have hU : U.card ≤ q := by
      calc U.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ _
        _ = q := by simp
    simp only [Finset.card_empty, show (0:ℕ) ≠ 2 from by norm_num, if_false, if_true, zero_add]
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simp_all
    · have : q * U.card + (q - U.card) = (q - 1) * U.card + q := by
        zify [hU, hq]; ring
      omega
  · have h1 : ∀ a : Fin q, (if (nxt O a).card = 1 then (insert a U).card else 0) ≤
        U.card * (if (nxt O a).card = 1 then 1 else 0) := by
      intro a
      rw [card_nxt]
      by_cases ha : a ∈ O
      · rw [Finset.insert_eq_of_mem (hOU ha)]; split_ifs <;> simp_all
      · simp only [ha, if_false]; split_ifs <;> omega
    calc (∑ a, if (nxt O a).card = 1 then (insert a U).card else 0)
        ≤ ∑ a, U.card * (if (nxt O a).card = 1 then 1 else 0) := Finset.sum_le_sum (fun a _ => h1 a)
      _ = U.card * ((if O.card = 1 + 1 then 1 + 1 else 0) +
            (if O.card + 1 = 1 then q - O.card else 0)) := by rw [← Finset.mul_sum, cnt]
      _ ≤ _ := by
        simp only [h0, if_false, add_zero]
        split_ifs <;> simp_all <;> omega

lemma YY_succ0 (m : ℕ) : YY q (m+1) 0 = YY q m 1 := by
  unfold YY
  rw [sum_cons, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  simp only [oddS_cons, usedS_cons]
  exact cntY0 _ _ (oddS_sub g)

lemma YY_succ1 (m : ℕ) :
    YY q (m+1) 1 ≤ 2 * YY q m 2 + (q - 1) * YY q m 0 + q * NN q m 0 := by
  unfold YY NN
  rw [sum_cons, Finset.sum_comm]
  simp only [oddS_cons, usedS_cons]
  calc (∑ g : Fin m → Fin q, ∑ a, if (nxt (oddS g) a).card = 1 then (insert a (usedS g)).card else 0)
      ≤ ∑ g : Fin m → Fin q, ((if (oddS g).card = 2 then 2 * (usedS g).card else 0) +
          (if (oddS g).card = 0 then (q - 1) * (usedS g).card + q else 0)) :=
        Finset.sum_le_sum (fun g _ => cntY1 _ _ (oddS_sub g))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_assoc]
      congr 1
      · refine Finset.sum_congr rfl (fun g _ => ?_); split_ifs <;> simp
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun g _ => ?_); split_ifs <;> simp

lemma YY_le_q (m w : ℕ) : YY q m w ≤ q * NN q m w := by
  unfold YY NN
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun g _ => ?_)
  split_ifs
  · simpa using usedS_card_le g
  · simp

lemma YY_le_m (m w : ℕ) : YY q m w ≤ m * NN q m w := by
  unfold YY NN
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun g _ => ?_)
  split_ifs
  · simpa using usedS_card_le' g
  · simp

lemma NN_two_four (m : ℕ) : NN q m 2 + NN q m 4 ≤ q ^ m := by
  unfold NN
  rw [← Finset.sum_add_distrib]
  calc (∑ f : Fin m → Fin q, ((if (oddS f).card = 2 then 1 else 0) +
        (if (oddS f).card = 4 then 1 else 0)))
      ≤ ∑ f : Fin m → Fin q, 1 := Finset.sum_le_sum (fun f _ => by split_ifs <;> omega)
    _ = q ^ m := by simp

lemma NN_le (m w : ℕ) : NN q m w ≤ q ^ m := by
  unfold NN
  calc (∑ f : Fin m → Fin q, if (oddS f).card = w then 1 else 0)
      ≤ ∑ f : Fin m → Fin q, 1 := Finset.sum_le_sum (fun f _ => by split_ifs <;> omega)
    _ = q ^ m := by simp


lemma oddS_zero (f : Fin 0 → Fin q) : oddS f = ∅ := by
  ext c; simp [oddS]

lemma usedS_zero (f : Fin 0 → Fin q) : usedS f = ∅ := by
  ext c; simp [usedS]

lemma NN_zero (w : ℕ) (hw : w ≠ 0) : NN q 0 w = 0 := by
  unfold NN
  refine Finset.sum_eq_zero (fun f _ => ?_)
  rw [oddS_zero]; simp [Ne.symm hw]

lemma YY_zero (w : ℕ) : YY q 0 w = 0 := by
  unfold YY
  refine Finset.sum_eq_zero (fun f _ => ?_)
  rw [usedS_zero]; simp

lemma E_bound (m : ℕ) : NN q (m+1) 0 ≤ q ^ m := by
  rw [NN_succ]; simp only [zero_add, one_mul, nonpos_iff_eq_zero, one_ne_zero, if_false, add_zero]
  exact NN_le m 1

lemma T2_bound (hq : 13 ≤ q) (m : ℕ) : NN q (m+3) 2 + 9 * q ^ (m+1) ≤ 6 * q * q ^ (m+1) := by
  have h1 := NN_succ (q := q) (m+2) 2
  have h2 := NN_succ (q := q) (m+1) 3
  have h3 := NN_succ (q := q) (m+1) 1
  have h4 := NN_two_four (q := q) (m+1)
  have h5 := E_bound (q := q) m
  simp only [show (1:ℕ) ≤ 2 from by norm_num, show (1:ℕ) ≤ 3 from by norm_num, le_refl, if_true,
    show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, show 1 - 1 = 0 from rfl] at h1 h2 h3
  rw [show m + 2 + 1 = m + 3 from rfl] at h1
  rw [show m + 1 + 1 = m + 2 from rfl] at h2 h3
  have e1 : q + 1 - 2 = q - 1 := by omega
  have e2 : q + 1 - 3 = q - 2 := by omega
  have e3 : q + 1 - 1 = q := by omega
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  have hpow : q ^ (m+1) = q * q ^ m := by ring
  set a := NN q (m+1) 2
  set b := NN q (m+1) 4
  set e := NN q (m+1) 0
  set Q := q ^ m
  zify [show 1 ≤ q by omega, show 2 ≤ q by omega] at h1 h2 h3 h4 h5 hpow ⊢
  rw [h1, h2, h3, hpow]
  rw [hpow] at h4
  have hq' : (13:ℤ) ≤ q := by exact_mod_cast hq
  have ha : (0:ℤ) ≤ a := by positivity
  have hb : (0:ℤ) ≤ b := by positivity
  have he : (0:ℤ) ≤ e := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℤ) ≤ 5 * q - 8),
    mul_le_mul_of_nonneg_left h5 (by nlinarith : (0:ℤ) ≤ q * (q - 1)),
    mul_nonneg (by linarith : (0:ℤ) ≤ 5 * q - 20) hb]

lemma W_bound (hq : 13 ≤ q) : ∀ m, q * YY q m 0 ≤ q ^ m := by
  have hq1 : 1 ≤ q := by omega
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [YY_zero]
    | 1, _ => rw [YY_succ0, YY_zero]; simp
    | 2, _ =>
      rw [YY_succ0]
      have h := YY_succ1 (q := q) 0
      rw [YY_zero, YY_zero] at h
      have h' := NN_le (q := q) 0 0
      have : YY q 1 1 ≤ q := by nlinarith
      nlinarith
    | 3, _ =>
      rw [YY_succ0]
      have h := YY_succ1 (q := q) 1
      have h1 : YY q 1 2 = 0 := by
        have := YY_le_m (q := q) 1 2
        have h2 : NN q 1 2 = 0 := by
          rw [NN_succ]; simp [NN_zero]
        rw [h2] at this; omega
      have h3 : YY q 1 0 = 0 := by rw [YY_succ0, YY_zero]
      have h4 : NN q 1 0 = 0 := by rw [NN_succ]; simp [NN_zero]
      rw [h1, h3, h4] at h
      simp at h; rw [h]; simp
    | 4, ih =>
      rw [YY_succ0]
      have h := YY_succ1 (q := q) 2
      have h1 := YY_le_m (q := q) 2 2
      have h2 := NN_le (q := q) 2 2
      have h3 := ih 2 (by norm_num)
      have h4 := E_bound (q := q) 1
      have h3' : YY q 2 0 ≤ q := by
        have : q * YY q 2 0 ≤ q * q := by simpa [sq] using h3
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hq' : (13:ℕ) ≤ q := hq
      zify [hq1] at h h1 h2 h3' h4 ⊢
      have : (YY q 3 1 : ℤ) ≤ 6 * q ^ 2 - q := by nlinarith
      have hq0 : (0:ℤ) ≤ q := by positivity
      have hq13 : (13:ℤ) ≤ q := by exact_mod_cast hq
      nlinarith [mul_le_mul_of_nonneg_left this hq0,
        mul_nonneg (mul_nonneg hq0 hq0) (by nlinarith : (0:ℤ) ≤ q * q - 6 * q + 1)]
    | k + 5, ih =>
      rw [show k + 5 = (k + 4) + 1 from rfl, YY_succ0]
      have h := YY_succ1 (q := q) (k+3)
      rw [show k + 3 + 1 = k + 4 from rfl] at h
      have h1 := YY_le_q (q := q) (k+3) 2
      have h2 := T2_bound hq k
      have h3 := ih (k+3) (by omega)
      have h4 := E_bound (q := q) (k+2)
      have hq' : (13:ℤ) ≤ q := by exact_mod_cast hq
      have hp : 0 < q ^ (k+1) := by positivity
      zify [hq1] at h h1 h2 h3 h4 ⊢
      have e1 : (q:ℤ) ^ (k + 3) = q * q * q ^ (k+1) := by ring
      have e2 : (q:ℤ) ^ (k + 2) = q * q ^ (k+1) := by ring
      have e3 : (q:ℤ) ^ (k + 5) = q * q * q * q * q ^ (k+1) := by ring
      rw [e1] at h3; rw [e2] at h4; rw [e3]
      have hp' : (0:ℤ) < q ^ (k+1) := by exact_mod_cast hp
      set P := (q:ℤ) ^ (k+1)
      have hN2 : (NN q (k + 3) 2 : ℤ) ≤ (6 * q - 9) * P := by linarith
      have hY2 : (YY q (k + 3) 2 : ℤ) ≤ q * ((6 * q - 9) * P) := by
        nlinarith [mul_le_mul_of_nonneg_left hN2 (by linarith : (0:ℤ) ≤ q)]
      have key : (q:ℤ) * YY q (k + 4) 1 ≤ q * q * (14 * q - 19) * P := by
        nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0:ℤ) ≤ q),
          mul_le_mul_of_nonneg_left hY2 (by linarith : (0:ℤ) ≤ 2 * q),
          mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℤ) ≤ q - 1),
          mul_le_mul_of_nonneg_left h4 (by nlinarith : (0:ℤ) ≤ q * q)]
      have : (q:ℤ) * q * (14 * q - 19) * P ≤ q * q * q * q * P := by
        have h5 : (14 * (q:ℤ) - 19) ≤ q * q := by nlinarith
        have h6 : (0:ℤ) ≤ q * q * P := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h5 h6]
      linarith


section transfer
variable {S : Type} [Fintype S] [DecidableEq S]

/-- the weight of a coloring for the sign pattern `ε` -/
def Gw (ε : S → Bool) (C : S → Fin q) : ℕ :=
  if ∀ c, Even (Finset.univ.filter fun i => C i = c ∧ ε i = true).card
  then (Finset.univ.filter fun c => ∃ i, C i = c ∧ ε i = true).card else 0

def Hw {A : Type} [Fintype A] [DecidableEq A] (f : A → Fin q) : ℕ :=
  if ∀ c, Even (Finset.univ.filter fun a => f a = c).card
  then (Finset.univ.filter fun c => ∃ a, f a = c).card else 0

lemma Gw_eq (ε : S → Bool) (C : S → Fin q) :
    Gw ε C = Hw (fun a : {i // ε i = true} => C a.1) := by
  unfold Gw Hw
  have h1 : ∀ c, (Finset.univ.filter fun i => C i = c ∧ ε i = true).card =
      (Finset.univ.filter fun a : {i // ε i = true} => C a.1 = c).card := by
    intro c
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨i, h2⟩, h1, rfl⟩
    · rintro ⟨a, h1, rfl⟩; exact ⟨h1, a.2⟩
  have h2 : (Finset.univ.filter fun c => ∃ i, C i = c ∧ ε i = true) =
      (Finset.univ.filter fun c => ∃ a : {i // ε i = true}, C a.1 = c) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨i, h1, h2⟩; exact ⟨i, h2, h1⟩
    · rintro ⟨i, h2, h1⟩; exact ⟨i, h1, h2⟩
  simp only [h1, h2]

lemma sum_restrict (p : S → Prop) [DecidablePred p] (F : ({i // p i} → Fin q) → ℕ) :
    ∑ C : S → Fin q, F (fun a => C a.1) =
      q ^ Fintype.card {i // ¬ p i} * ∑ f : {i // p i} → Fin q, F f := by
  rw [← Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd p (fun _ => Fin q)).symm
      (fun x => F x.1) (fun C => F (fun a => C a.1)) (fun x => by
        congr 1; funext a; simp [Equiv.piEquivPiSubtypeProd_symm_apply, a.2])]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  rw [Finset.mul_sum]

lemma sum_Hw_eq {A : Type} [Fintype A] [DecidableEq A] :
    ∑ f : A → Fin q, Hw f = YY q (Fintype.card A) 0 := by
  set e := Fintype.equivFin A
  unfold YY
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Fin q))) _ _ (fun f => ?_)
  set g := (e.arrowCongr (Equiv.refl (Fin q))) f
  have hg : ∀ a, f a = g (e a) := by
    intro a; simp [g, Equiv.arrowCongr_apply]
  unfold Hw
  have h1 : ∀ c, (Finset.univ.filter fun a => f a = c).card =
      (Finset.univ.filter fun j => g j = c).card := by
    intro c
    rw [← Finset.card_map e.toEmbedding]
    congr 1; ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩; rw [← hg]; exact ha
    · intro hj; exact ⟨e.symm j, by rw [hg]; simpa using hj, by simp⟩
  have h2 : (Finset.univ.filter fun c => ∃ a, f a = c) = usedS g := by
    ext c; simp only [usedS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨e a, (hg a).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, by rw [hg]; simp⟩
  have h3 : (∀ c, Even (Finset.univ.filter fun j => g j = c).card) ↔ (oddS g).card = 0 := by
    rw [Finset.card_eq_zero]
    constructor
    · intro h; ext c; simp [oddS, Nat.not_odd_iff_even.mpr (h c)]
    · intro h c
      by_contra hc
      have : c ∈ oddS g := by
        simp [oddS, Nat.not_even_iff_odd.mp hc]
      rw [h] at this; simp at this
  simp only [h1, h2, h3]

theorem Gw_bound (hq : 13 ≤ q) (ε : S → Bool) :
    q * ∑ C : S → Fin q, Gw ε C ≤ q ^ Fintype.card S := by
  simp only [Gw_eq]
  rw [sum_restrict (fun i => ε i = true) Hw, sum_Hw_eq]
  have h := W_bound hq (Fintype.card {i // ε i = true})
  have hc : Fintype.card {i // ε i = true} + Fintype.card {i // ¬ ε i = true} =
      Fintype.card S := by
    rw [Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le (fun i => ε i = true)
    omega
  calc q * (q ^ Fintype.card {i // ¬ε i = true} * YY q (Fintype.card {i // ε i = true}) 0)
      = q ^ Fintype.card {i // ¬ε i = true} * (q * YY q (Fintype.card {i // ε i = true}) 0) := by
        ring
    _ ≤ q ^ Fintype.card {i // ¬ε i = true} * q ^ Fintype.card {i // ε i = true} :=
        Nat.mul_le_mul_left _ h
    _ = q ^ Fintype.card S := by rw [← pow_add, add_comm, hc]

end transfer

end LQC

namespace LQ
open TolProdTest

variable {d : ℕ}

def sw (u : Fin 2 → Fin d) : Fin 2 → Fin d := fun j => u (Equiv.swap 0 1 j)

lemma sw_sw (u : Fin 2 → Fin d) : sw (sw u) = u := by
  funext j; simp [sw]

lemma eq_sw_iff (u v : Fin 2 → Fin d) : u = sw v ↔ v = sw u := by
  constructor
  · rintro rfl; exact (sw_sw v).symm
  · rintro rfl; exact (sw_sw u).symm

noncomputable def sgnB (e : Bool) : ℂ := if e then -1 else 1

noncomputable def loc (e : Bool) (u v : Fin 2 → Fin d) : ℂ :=
  ((if u = v then 1 else 0) + sgnB e * (if u = sw v then 1 else 0)) / 2

lemma loc_symm (e : Bool) (u v : Fin 2 → Fin d) : loc e u v = loc e v u := by
  unfold loc
  simp only [eq_sw_iff u v]
  by_cases h : u = v
  · subst h; simp
  · have h' : ¬ v = u := fun h'' => h h''.symm
    simp [h, h']

lemma loc_star (e : Bool) (u v : Fin 2 → Fin d) : star (loc e u v) = loc e u v := by
  unfold loc sgnB
  cases e <;> split_ifs <;> simp

lemma loc_add (u v : Fin 2 → Fin d) :
    loc false u v + loc true u v = if u = v then 1 else 0 := by
  unfold loc sgnB
  simp only [Bool.false_eq_true, if_true, if_false]
  split_ifs <;> ring

lemma ite_sw (u w : Fin 2 → Fin d) :
    (if u = sw w then (1 : ℂ) else 0) = if w = sw u then 1 else 0 := by
  simp only [eq_sw_iff u w]

lemma loc_mul_sum (e e' : Bool) (u v : Fin 2 → Fin d) :
    ∑ w, loc e u w * loc e' w v = if e = e' then loc e u v else 0 := by
  unfold loc
  have h1 : ∀ w : Fin 2 → Fin d,
      ((if u = w then (1:ℂ) else 0) + sgnB e * (if u = sw w then 1 else 0)) / 2 *
        (((if w = v then (1:ℂ) else 0) + sgnB e' * (if w = sw v then 1 else 0)) / 2) =
      ((if u = w then (if w = v then (1:ℂ) else 0) else 0)
        + sgnB e' * (if u = w then (if w = sw v then (1:ℂ) else 0) else 0)
        + sgnB e * (if w = sw u then (if w = v then (1:ℂ) else 0) else 0)
        + sgnB e * sgnB e' * (if w = sw u then (if w = sw v then (1:ℂ) else 0) else 0)) / 4 := by
    intro w
    rw [ite_sw u w]
    split_ifs <;> first | contradiction | ring
  simp only [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : (sw u = sw v) ↔ u = v := by
    constructor
    · intro h; have := congrArg sw h; simpa [sw_sw] using this
    · rintro rfl; rfl
  have h3 : (sw u = v) ↔ u = sw v := by
    rw [eq_sw_iff u v, eq_comm]
  simp only [h2, h3]
  cases e <;> cases e' <;> simp only [sgnB, Bool.false_eq_true, if_true, if_false] <;>
    split_ifs <;> first | contradiction | ring


noncomputable def piE {S : Type} [Fintype S] (d : ℕ) (ε : S → Bool) :
    Matrix (Fin 2 → S → Fin d) (Fin 2 → S → Fin d) ℂ :=
  Matrix.of fun x y => ∏ i, loc (ε i) (fun j => x j i) (fun j => y j i)

variable {S : Type} [Fintype S] [DecidableEq S]

lemma sum_prod_split (F : S → (Fin 2 → Fin d) → ℂ) :
    ∑ y : Fin 2 → S → Fin d, ∏ i, F i (fun j => y j i) = ∏ i, ∑ w, F i w := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piComm fun (_ : Fin 2) (_ : S) => Fin d) _ _ (fun y => rfl)

lemma piE_mul_apply (ε ε' : S → Bool) (x z : Fin 2 → S → Fin d) :
    (piE d ε * piE d ε') x z = if ε = ε' then piE d ε x z else 0 := by
  simp only [piE, mul_apply, of_apply, ← Finset.prod_mul_distrib]
  have key : (∑ y : Fin 2 → S → Fin d, ∏ i, (loc (ε i) (fun j => x j i) (fun j => y j i) *
      loc (ε' i) (fun j => y j i) (fun j => z j i))) =
      ∏ i, ∑ w, loc (ε i) (fun j => x j i) w * loc (ε' i) w (fun j => z j i) :=
    sum_prod_split (fun i w => loc (ε i) (fun j => x j i) w * loc (ε' i) w (fun j => z j i))
  rw [key]
  simp only [loc_mul_sum]
  by_cases h : ε = ε'
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, ε i ≠ ε' i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp [h]

lemma piE_mul (ε ε' : S → Bool) :
    piE d ε * piE d ε' = if ε = ε' then piE d ε else 0 := by
  ext x z
  rw [piE_mul_apply]
  split_ifs <;> simp

lemma piE_conjTranspose (ε : S → Bool) : (piE d ε)ᴴ = piE d ε := by
  ext x y
  simp only [conjTranspose_apply, piE, of_apply, star_prod, loc_star]
  exact Finset.prod_congr rfl (fun i _ => loc_symm _ _ _)

lemma piE_posSemidef (ε : S → Bool) : (piE d ε).PosSemidef := by
  have h : piE d ε = (piE d ε)ᴴ * piE d ε := by
    rw [piE_conjTranspose, piE_mul, if_pos rfl]
  rw [h]; exact posSemidef_conjTranspose_mul_self _

lemma sum_piE : ∑ ε : S → Bool, piE d ε = 1 := by
  ext x y
  simp only [Matrix.sum_apply, piE, of_apply]
  rw [← Fintype.prod_sum (fun i e => loc e (fun j => x j i) (fun j => y j i))]
  simp only [Fintype.sum_bool, add_comm (loc true _ _), loc_add]
  rw [Finset.prod_boole, one_apply]
  congr 1
  apply propext
  constructor
  · intro h; funext j i; exact congrFun (h i (Finset.mem_univ i)) j
  · rintro rfl i _; rfl

noncomputable def sgnP (e : Bool) (s : Equiv.Perm (Fin 2)) : ℂ :=
  if e = true ∧ s ≠ 1 then -1 else 1

lemma perm2_cases (s : Equiv.Perm (Fin 2)) : s = 1 ∨ s = Equiv.swap 0 1 := by
  revert s; decide

lemma loc_perm (s : Equiv.Perm (Fin 2)) (u v : Fin 2 → Fin d) :
    (if u = (fun j => v (s.symm j)) then (1:ℂ) else 0) = ∑ e, sgnP e s * loc e u v := by
  rcases perm2_cases s with rfl | rfl
  · simp only [Fintype.sum_bool, sgnP]
    rw [show (fun j => v ((1 : Equiv.Perm (Fin 2)).symm j)) = v from rfl, ← loc_add]
    simp; ring
  · simp only [Fintype.sum_bool, sgnP]
    rw [show (fun j => v ((Equiv.swap (0 : Fin 2) 1).symm j)) = sw v from by
      funext j; simp [sw]]
    have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
    simp only [hne, ne_eq, not_false_eq_true, and_true, if_true, Bool.false_eq_true, and_false,
      if_false, loc, sgnB]
    split_ifs <;> ring

lemma regPermOp_eq (τ : S → Equiv.Perm (Fin 2)) :
    regPermOp d τ = ∑ ε : S → Bool, (∏ i, sgnP (ε i) (τ i)) • piE d ε := by
  ext x y
  simp only [regPermOp, Matrix.sum_apply, Matrix.smul_apply, piE, of_apply, smul_eq_mul]
  have h1 : (x = fun j i => y ((τ i).symm j) i) ↔
      ∀ i ∈ (Finset.univ : Finset S), (fun j => x j i) = (fun j => y ((τ i).symm j) i) := by
    constructor
    · rintro rfl i _; rfl
    · intro h; funext j i; exact congrFun (h i (Finset.mem_univ i)) j
  rw [show (if x = (fun j i => y ((τ i).symm j) i) then (1:ℂ) else 0) =
      ∏ i, (if (fun j => x j i) = (fun j => y ((τ i).symm j) i) then (1:ℂ) else 0) from by
    by_cases hx : x = (fun j i => y ((τ i).symm j) i)
    · rw [if_pos hx]; symm
      exact Finset.prod_eq_one (fun i hi => if_pos (h1.mp hx i hi))
    · rw [if_neg hx]; symm
      have : ¬ ∀ i ∈ (Finset.univ : Finset S),
          (fun j => x j i) = (fun j => y ((τ i).symm j) i) := fun h => hx (h1.mpr h)
      push_neg at this
      obtain ⟨i, hi, hne⟩ := this
      exact Finset.prod_eq_zero hi (if_neg hne)]
  have hloc : ∀ i, (if (fun j => x j i) = (fun j => y ((τ i).symm j) i) then (1:ℂ) else 0) =
      ∑ e, sgnP e (τ i) * loc e (fun j => x j i) (fun j => y j i) :=
    fun i => loc_perm (τ i) (fun j => x j i) (fun j => y j i)
  simp only [hloc]
  rw [Fintype.prod_sum]
  simp only [← Finset.prod_mul_distrib]


lemma sum_perm2 (f : Equiv.Perm (Fin 2) → ℂ) : ∑ s, f s = f 1 + f (Equiv.swap 0 1) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} from by decide]
  rw [Finset.sum_pair (by decide)]

/-- the 0/1 coefficient of `piE ε` in `symProjOn d C T 2` -/
noncomputable def chiR {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (T : Finset ι)
    (ε : S → Bool) : ℝ :=
  if ∀ c ∈ T, Even (Finset.univ.filter fun i => C i = c ∧ ε i = true).card then 1 else 0

lemma coeff_eq {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (T : Finset ι)
    (ε : S → Bool) :
    ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ σ : ι → Equiv.Perm (Fin 2), ∏ i, sgnP (ε i) (if C i ∈ T then σ (C i) else 1) =
      (chiR C T ε : ℂ) := by
  have h1 : ∀ σ : ι → Equiv.Perm (Fin 2),
      ∏ i, sgnP (ε i) (if C i ∈ T then σ (C i) else 1) =
      ∏ c, ∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then σ c else 1) := by
    intro σ
    rw [← Finset.prod_fiberwise Finset.univ C]
    refine Finset.prod_congr rfl (fun c _ => Finset.prod_congr rfl (fun i hi => ?_))
    rw [(Finset.mem_filter.mp hi).2]
  simp only [h1]
  rw [← Fintype.prod_sum (fun c s => ∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then s else 1))]
  simp only [sum_perm2]
  have hsw : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
  have h2 : ∀ c : ι, (∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then (1 : Equiv.Perm (Fin 2)) else 1)) +
      (∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then Equiv.swap 0 1 else 1)) =
      2 * (if c ∈ T → Even (Finset.univ.filter fun i => C i = c ∧ ε i = true).card
        then 1 else 0) := by
    intro c
    by_cases hc : c ∈ T
    · simp only [hc, if_true, true_implies]
      have e1 : ∏ i ∈ Finset.univ.filter (fun i => C i = c), sgnP (ε i) 1 = 1 :=
        Finset.prod_eq_one (fun i _ => by simp [sgnP])
      have e2 : ∏ i ∈ Finset.univ.filter (fun i => C i = c), sgnP (ε i) (Equiv.swap 0 1) =
          (-1) ^ (Finset.univ.filter fun i => C i = c ∧ ε i = true).card := by
        simp only [sgnP, hsw, ne_eq, not_false_eq_true, and_true]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
          Finset.filter_filter]
      rw [e1, e2]
      split_ifs with he
      · rw [he.neg_one_pow]; ring
      · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
    · simp only [hc, if_false, false_implies, if_true]
      rw [Finset.prod_eq_one (fun i _ => by simp [sgnP])]
      ring
  simp only [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul, Finset.prod_boole]
  simp only [chiR, Finset.mem_univ, true_implies]
  split_ifs <;> simp

lemma symProjOn_eq {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (T : Finset ι) :
    symProjOn d C T 2 = ∑ ε : S → Bool, (chiR C T ε : ℂ) • piE d ε := by
  unfold symProjOn
  simp only [regPermOp_eq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [← Finset.sum_smul, ← Finset.mul_sum, ← coeff_eq C T ε]
  norm_num

/-- products of diagonal combinations -/
lemma diag_mul (α β : (S → Bool) → ℂ) :
    (∑ ε, α ε • piE d ε) * (∑ ε, β ε • piE d ε) = ∑ ε, (α ε * β ε) • piE d ε := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, piE_mul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma diag_posSemidef (r : (S → Bool) → ℝ) (hr : ∀ ε, 0 ≤ r ε) :
    (∑ ε, (r ε : ℂ) • piE d ε).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro ε _
  exact (piE_posSemidef ε).smul (by exact_mod_cast hr ε)

end LQ


namespace LQ
open TolProdTest

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

lemma chiR_id (T : Finset S) (ε : S → Bool) :
    chiR (id : S → S) T ε = if ∀ i ∈ T, ε i = false then 1 else 0 := by
  unfold chiR
  have h : ∀ i, (Finset.univ.filter fun j => id j = i ∧ ε j = true).card =
      if ε i = true then 1 else 0 := by
    intro i
    by_cases hi : ε i = true
    · rw [if_pos hi, Finset.card_eq_one]; exact ⟨i, by ext j; simp; rintro rfl; exact hi⟩
    · rw [if_neg hi, Finset.card_eq_zero]; ext j; simp; rintro rfl; simpa using hi
  simp only [h]
  congr 1
  apply propext
  constructor
  · intro H i hi; have := H i hi; split_ifs at this with h1
    · simp at this
    · simpa using h1
  · intro H i hi; simp [H i hi]

noncomputable def lamR {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (c : ι)
    (ε : S → Bool) : ℝ :=
  (chiR C {c} ε - chiR (id : S → S) (Finset.univ.filter fun i => C i = c) ε) *
    chiR C (Finset.univ.erase c) ε

lemma lambdaCc_eq {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (c : ι) :
    lambdaCc d C c = ∑ ε : S → Bool, (lamR C c ε : ℂ) • piE d ε := by
  unfold lambdaCc
  rw [symProjOn_eq, symProjOn_eq, symProjOn_eq, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  rw [diag_mul]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  simp [lamR]

lemma lamR_eq {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (c : ι) (ε : S → Bool) :
    lamR C c ε =
      (if ∀ c', Even (Finset.univ.filter fun i => C i = c' ∧ ε i = true).card then 1 else 0) *
      (if ∃ i, C i = c ∧ ε i = true then 1 else 0) := by
  unfold lamR
  rw [chiR_id]
  unfold chiR
  simp only [Finset.mem_singleton, forall_eq, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
    Finset.mem_filter, true_and]
  have hZ : (∀ i, C i = c → ε i = false) ↔ ¬ ∃ i, C i = c ∧ ε i = true := by
    constructor
    · rintro h ⟨i, h1, h2⟩; simp [h i h1] at h2
    · intro h i hi; by_contra h'; exact h ⟨i, hi, by simpa using h'⟩
  simp only [hZ]
  by_cases hE : ∀ c', Even (Finset.univ.filter fun i => C i = c' ∧ ε i = true).card
  · rw [if_pos (hE c), if_pos (fun c' _ => hE c'), if_pos hE]
    split_ifs <;> simp
  · rw [if_neg hE]
    push_neg at hE
    obtain ⟨c0, hc0⟩ := hE
    by_cases hc : c0 = c
    · subst hc
      rw [if_neg hc0]
      have : ∃ i, C i = c0 ∧ ε i = true := by
        by_contra h
        apply hc0
        rw [show (Finset.univ.filter fun i => C i = c0 ∧ ε i = true) = ∅ from by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; intro h'; exact h ⟨i, h'⟩]
        simp
      rw [if_neg (not_not.mpr this)]
      simp
    · have hn : ¬ (∀ c_1 : ι, ¬c_1 = c →
          Even (Finset.univ.filter fun i => C i = c_1 ∧ ε i = true).card) :=
        fun h => hc0 (h c0 hc)
      simp only [hn, if_false, mul_zero, zero_mul]

lemma lamR_sum {q : ℕ} (C : S → Fin q) (ε : S → Bool) :
    ∑ c, lamR C c ε = (LQC.Gw ε C : ℝ) := by
  simp only [lamR_eq, ← Finset.mul_sum, LQC.Gw]
  split_ifs with h
  · simp only [one_mul, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  · simp

end LQ

namespace LQ
open TolProdTest

lemma chi_diff_le {n q : ℕ} (C : Fin n → Fin q) (ε : Fin n → Bool) :
    chiR C Finset.univ ε - chiR (id : Fin n → Fin n) Finset.univ ε ≤ (LQC.Gw ε C : ℝ) := by
  rw [chiR_id]
  unfold chiR LQC.Gw
  simp only [Finset.mem_univ, true_implies]
  by_cases hE : ∀ c, Even (Finset.univ.filter fun i => C i = c ∧ ε i = true).card
  · simp only [hE, implies_true, if_true]
    by_cases hz : ∀ i, ε i = false
    · simp only [hz, implies_true, if_true, sub_self, Nat.cast_nonneg]
    · simp only [hz, if_false, sub_zero]
      push_neg at hz
      obtain ⟨i, hi⟩ := hz
      have hmem : C i ∈ Finset.univ.filter fun c => ∃ i, C i = c ∧ ε i = true := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, rfl, by simpa using hi⟩
      have h1 : 1 ≤ (Finset.univ.filter fun c => ∃ i, C i = c ∧ ε i = true).card :=
        Finset.card_pos.mpr ⟨C i, hmem⟩
      have h2 : (1:ℝ) ≤ ((Finset.univ.filter fun c => ∃ i, C i = c ∧ ε i = true).card : ℝ) := by
        exact_mod_cast h1
      convert h2 using 3
      ext c; simp
  · simp only [hE, if_false, Nat.cast_zero, zero_sub, neg_nonpos]
    split_ifs <;> norm_num

lemma avg_coef_eq {n d q : ℕ} (coef : (Fin n → Fin q) → (Fin n → Bool) → ℝ) :
    ∑ C : Fin n → Fin q, ∑ ε : Fin n → Bool, (coef C ε : ℂ) • piE d ε =
      ∑ ε : Fin n → Bool, ((∑ C, coef C ε : ℝ) : ℂ) • piE d ε := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [← Finset.sum_smul]; push_cast; rfl

end LQ

open TolProdTest in
theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (q : ℕ) (hq : 13 ≤ q) :
    ((q : ℂ)⁻¹ • (1 : Matrix (Fin 2 → Config n d) (Fin 2 → Config n d) ℂ) -
        ((q : ℂ) ^ n)⁻¹ • ∑ C : Fin n → Fin q, ∑ c : Fin q, lambdaCc d C c).PosSemidef ∧
    ((q : ℂ)⁻¹ • (1 : Matrix (Fin 2 → Config n d) (Fin 2 → Config n d) ℂ) -
        ((q : ℂ) ^ n)⁻¹ • ∑ C : Fin n → Fin q, (symProjBlocks d C 2 - qk (Fin n) d 2)).PosSemidef := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hW : ∀ ε : Fin n → Bool,
      ((q:ℝ) ^ n)⁻¹ * ∑ C : Fin n → Fin q, (LQC.Gw ε C : ℝ) ≤ (q:ℝ)⁻¹ := by
    intro ε
    have h := LQC.Gw_bound hq ε
    rw [Fintype.card_fin] at h
    have h' : (q:ℝ) * ∑ C : Fin n → Fin q, (LQC.Gw ε C : ℝ) ≤ (q:ℝ) ^ n := by exact_mod_cast h
    have hqn : (0:ℝ) < (q:ℝ) ^ n := by positivity
    rw [inv_mul_le_iff₀ hqn]
    rw [show (q:ℝ) ^ n * (q:ℝ)⁻¹ = (q:ℝ) ^ n / q from rfl, le_div_iff₀ hq0]
    linarith
  -- the identity in terms of the projectors piE
  have hone : (1 : Matrix (Fin 2 → Config n d) (Fin 2 → Config n d) ℂ) =
      ∑ ε : Fin n → Bool, ((1:ℝ) : ℂ) • LQ.piE d ε := by
    rw [← LQ.sum_piE (d := d) (S := Fin n)]; simp
  constructor
  · have hL : ∑ C : Fin n → Fin q, ∑ c : Fin q, lambdaCc d C c =
        ∑ ε : Fin n → Bool, ((∑ C : Fin n → Fin q, (LQC.Gw ε C : ℝ) : ℝ) : ℂ) • LQ.piE d ε := by
      rw [← LQ.avg_coef_eq (d := d) (fun C ε => (LQC.Gw ε C : ℝ))]
      refine Finset.sum_congr rfl (fun C _ => ?_)
      simp only [LQ.lambdaCc_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ε _ => ?_)
      rw [← Finset.sum_smul, ← LQ.lamR_sum C ε]; push_cast; rfl
    rw [hL, hone, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have : ∀ ε : Fin n → Bool,
        (q:ℂ)⁻¹ • (((1:ℝ):ℂ) • LQ.piE d ε) - ((q:ℂ) ^ n)⁻¹ •
          (((∑ C : Fin n → Fin q, (LQC.Gw ε C : ℝ) : ℝ) : ℂ) • LQ.piE d ε) =
        ((((q:ℝ)⁻¹ - ((q:ℝ) ^ n)⁻¹ * ∑ C : Fin n → Fin q, (LQC.Gw ε C : ℝ)) : ℝ) : ℂ) •
          LQ.piE d ε := by
      intro ε
      rw [smul_smul, smul_smul, ← sub_smul]
      congr 1; push_cast; ring
    simp only [this]
    apply LQ.diag_posSemidef
    intro ε; linarith [hW ε]
  · have hL : ∑ C : Fin n → Fin q, (symProjBlocks d C 2 - qk (Fin n) d 2) =
        ∑ ε : Fin n → Bool, ((∑ C : Fin n → Fin q,
          (LQ.chiR C Finset.univ ε - LQ.chiR (id : Fin n → Fin n) Finset.univ ε) : ℝ) : ℂ) •
            LQ.piE d ε := by
      rw [← LQ.avg_coef_eq (d := d)]
      refine Finset.sum_congr rfl (fun C _ => ?_)
      unfold symProjBlocks qk symProjBlocks
      rw [LQ.symProjOn_eq, LQ.symProjOn_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun ε _ => ?_)
      rw [← sub_smul]; push_cast; rfl
    rw [hL, hone, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have : ∀ ε : Fin n → Bool,
        (q:ℂ)⁻¹ • (((1:ℝ):ℂ) • LQ.piE d ε) - ((q:ℂ) ^ n)⁻¹ •
          (((∑ C : Fin n → Fin q, (LQ.chiR C Finset.univ ε -
            LQ.chiR (id : Fin n → Fin n) Finset.univ ε) : ℝ) : ℂ) • LQ.piE d ε) =
        ((((q:ℝ)⁻¹ - ((q:ℝ) ^ n)⁻¹ * ∑ C : Fin n → Fin q, (LQ.chiR C Finset.univ ε -
            LQ.chiR (id : Fin n → Fin n) Finset.univ ε)) : ℝ) : ℂ) • LQ.piE d ε := by
      intro ε
      rw [smul_smul, smul_smul, ← sub_smul]
      congr 1; push_cast; ring
    simp only [this]
    apply LQ.diag_posSemidef
    intro ε
    have h1 : ∑ C : Fin n → Fin q, (LQ.chiR C Finset.univ ε -
        LQ.chiR (id : Fin n → Fin n) Finset.univ ε) ≤ ∑ C : Fin n → Fin q, (LQC.Gw ε C : ℝ) :=
      Finset.sum_le_sum (fun C _ => LQ.chi_diff_le C ε)
    have h2 : ((q:ℝ) ^ n)⁻¹ * ∑ C : Fin n → Fin q, (LQ.chiR C Finset.univ ε -
        LQ.chiR (id : Fin n → Fin n) Finset.univ ε) ≤
        ((q:ℝ) ^ n)⁻¹ * ∑ C : Fin n → Fin q, (LQC.Gw ε C : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [hW ε]
