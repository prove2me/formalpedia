-- Prove2me | solution 1 for QZeroSum19.GK.expected_potential_step
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T12:00:23.522522+00:00
-- url     : https://prove2.me/submissions/7f35596c-de74-4bc5-9f33-80f0c55e881a

import Mathlib
import Definitions.hex_e2.hex_39.Def_QZeroSum19_GK_Setting

open Matrix QZeroSum19.GK

lemma qz_exp_le (t : ℝ) (ht : |t| ≤ 1) : Real.exp t ≤ 1 + t + t ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le ht
  linarith [(abs_le.mp this).2]

lemma qz_update {n m : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (η : ℝ) (a : Fin m) (b : Fin n) :
    potential A (x + η • Pi.single b 1) (y + η • Pi.single a 1) =
      potential A x y * (∑ j, gibbs (-(Aᵀ *ᵥ x)) j * Real.exp (-η * A b j)) *
        (∑ i, gibbs (A *ᵥ y) i * Real.exp (η * A i a)) := by
  have hP : 0 < ∑ j, Real.exp (-(Aᵀ *ᵥ x) j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hQ : 0 < ∑ i, Real.exp ((A *ᵥ y) i) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h1 : ∀ j, (Aᵀ *ᵥ (x + η • Pi.single b 1)) j = (Aᵀ *ᵥ x) j + η * A b j := by
    intro j
    simp [mulVec_add, mulVec_smul, mulVec_single]
  have h2 : ∀ i, (A *ᵥ (y + η • Pi.single a 1)) i = (A *ᵥ y) i + η * A i a := by
    intro i
    simp [mulVec_add, mulVec_smul, mulVec_single]
  unfold potential gibbs
  simp only [h1, h2, Pi.neg_apply]
  have e1 : ∑ j, Real.exp (-((Aᵀ *ᵥ x) j + η * A b j)) =
      ∑ j, Real.exp (-(Aᵀ *ᵥ x) j) * Real.exp (-η * A b j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add]; ring_nf
  have e2 : ∑ i, Real.exp ((A *ᵥ y) i + η * A i a) =
      ∑ i, Real.exp ((A *ᵥ y) i) * Real.exp (η * A i a) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_add]
  rw [e1, e2]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp

theorem solution {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (x : Fin n → ℝ) (y : Fin m → ℝ) (η : ℝ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / 2) :
    ∑ a, ∑ b, gibbs (-(Aᵀ *ᵥ x)) a * gibbs (A *ᵥ y) b *
        potential A (x + η • Pi.single b 1) (y + η • Pi.single a 1) ≤
      potential A x y * (1 + 3 * η ^ 2) := by
  have hpot : 0 ≤ potential A x y := by
    unfold potential
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero]; positivity
  set p := gibbs (-(Aᵀ *ᵥ x)) with hp
  set q := gibbs (A *ᵥ y) with hq
  have pnn : ∀ j, 0 ≤ p j := fun j => div_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have qnn : ∀ i, 0 ≤ q i := fun j => div_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have psum : ∑ j, p j = 1 := by
    rw [hp]; unfold gibbs; rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩).ne'
  have qsum : ∑ i, q i = 1 := by
    rw [hq]; unfold gibbs; rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩).ne'
  simp only [qz_update hm hn]
  set S1 : Fin n → ℝ := fun b => ∑ j, p j * Real.exp (-η * A b j) with hS1
  set S2 : Fin m → ℝ := fun a => ∑ i, q i * Real.exp (η * A i a) with hS2
  have hsplit : ∑ a, ∑ b, p a * q b * (potential A x y * S1 b * S2 a) =
      potential A x y * ((∑ b, q b * S1 b) * (∑ a, p a * S2 a)) := by
    rw [mul_comm (∑ b, q b * S1 b), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ hpot
  set V := ∑ b, ∑ j, q b * A b j * p j with hV
  have hsq : ∀ i j, (A i j) ^ 2 ≤ 1 := fun i j => by
    have := hA i j; nlinarith [abs_nonneg (A i j), sq_abs (A i j)]
  have hη2 : η ^ 2 ≤ 1 := by nlinarith
  have F1 : ∑ b, q b * S1 b ≤ 1 + η ^ 2 - η * V := by
    have : ∀ b, S1 b ≤ ∑ j, p j * (1 - η * A b j + η ^ 2) := fun b =>
      Finset.sum_le_sum fun j _ => by
        refine mul_le_mul_of_nonneg_left ?_ (pnn j)
        have hab : |-η * A b j| ≤ 1 := by
          rw [abs_mul, abs_neg, abs_of_nonneg hη0]
          nlinarith [hA b j, abs_nonneg (A b j)]
        have := qz_exp_le _ hab
        nlinarith [hsq b j, mul_nonneg (sq_nonneg η) (sq_nonneg (A b j))]
    calc ∑ b, q b * S1 b ≤ ∑ b, q b * ∑ j, p j * (1 - η * A b j + η ^ 2) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (this b) (qnn b)
      _ = 1 + η ^ 2 - η * V := by
          have hin : ∀ b, ∑ j, p j * (1 - η * A b j + η ^ 2) =
              (1 + η ^ 2) - η * ∑ j, A b j * p j := by
            intro b
            have : ∀ j, p j * (1 - η * A b j + η ^ 2) = p j * (1 + η ^ 2) - η * (A b j * p j) :=
              fun j => by ring
            simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, psum,
              one_mul]
          simp only [hin, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, qsum, one_mul, hV]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have F2 : ∑ a, p a * S2 a ≤ 1 + η ^ 2 + η * V := by
    have : ∀ a, S2 a ≤ ∑ i, q i * (1 + η * A i a + η ^ 2) := fun a =>
      Finset.sum_le_sum fun i _ => by
        refine mul_le_mul_of_nonneg_left ?_ (qnn i)
        have hab : |η * A i a| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hη0]
          nlinarith [hA i a, abs_nonneg (A i a)]
        have := qz_exp_le _ hab
        nlinarith [hsq i a, mul_nonneg (sq_nonneg η) (sq_nonneg (A i a))]
    calc ∑ a, p a * S2 a ≤ ∑ a, p a * ∑ i, q i * (1 + η * A i a + η ^ 2) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (this a) (pnn a)
      _ = 1 + η ^ 2 + η * V := by
          have hin : ∀ a, ∑ i, q i * (1 + η * A i a + η ^ 2) =
              (1 + η ^ 2) + η * ∑ i, A i a * q i := by
            intro a
            have : ∀ i, q i * (1 + η * A i a + η ^ 2) = q i * (1 + η ^ 2) + η * (A i a * q i) :=
              fun i => by ring
            simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, qsum,
              one_mul]
          simp only [hin]
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, psum, one_mul, hV]
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
          ring
  have S1nn : ∀ b, 0 ≤ S1 b := fun b =>
    Finset.sum_nonneg fun j _ => mul_nonneg (pnn j) (Real.exp_pos _).le
  have S2nn : ∀ a, 0 ≤ S2 a := fun a =>
    Finset.sum_nonneg fun i _ => mul_nonneg (qnn i) (Real.exp_pos _).le
  have G1 : 0 ≤ ∑ b, q b * S1 b := Finset.sum_nonneg fun b _ => mul_nonneg (qnn b) (S1nn b)
  have G2 : 0 ≤ ∑ a, p a * S2 a := Finset.sum_nonneg fun a _ => mul_nonneg (pnn a) (S2nn a)
  calc (∑ b, q b * S1 b) * (∑ a, p a * S2 a) ≤ (1 + η ^ 2 - η * V) * (1 + η ^ 2 + η * V) :=
        mul_le_mul F1 F2 G2 (G1.trans F1)
    _ ≤ 1 + 3 * η ^ 2 := by nlinarith [sq_nonneg (η * V), sq_nonneg η]
