-- Prove2me | solution 1 for ChoiceCDLP.Asymptotic.dp_le_cdlp
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:17:51.133806+00:00
-- url     : https://prove2.me/submissions/e2294fa7-46c5-4fcd-8f84-88ac0a26eed9

import Mathlib
import Definitions.hex_e1.hex_f4.Def_ChoiceCDLP_Asymptotic_ChoiceNetwork
import Definitions.hex_a2.hex_b7.Def_ChoiceCDLP_Asymptotic_cdlpValue
import Definitions.hex_8f.hex_49.Def_ChoiceCDLP_Asymptotic_dpValue
set_option autoImplicit false
namespace ChoiceCDLP.Asymptotic

lemma lin_comb {n : ℕ} (S : Finset (Fin n)) (a : Fin n → ℝ) (a0 : ℝ)
    (tj : Fin n → Finset (Fin n) → ℝ) (t0 : Finset (Fin n) → ℝ) (f : Finset (Fin n) → ℝ) :
    ∑ S' : Finset (Fin n), f S' * (∑ j ∈ S, a j * tj j S' + a0 * t0 S' + if S' = S then 1 else 0)
      = ∑ j ∈ S, a j * (∑ S' : Finset (Fin n), f S' * tj j S') + a0 * (∑ S' : Finset (Fin n), f S' * t0 S') + f S := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  congr 2
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S' _ => by ring
  · refine Finset.sum_congr rfl fun S' _ => by ring

lemma key {m n : ℕ} (N : ChoiceNetwork m n) (k : ℕ) : ∀ x : Fin m → ℕ,
    ∃ t, cdlpFeasible N x k t ∧ valueToGo N k x ≤ cdlpObjective N t := by
  induction k with
  | zero =>
    intro x
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun i => by simp, by simp⟩, ?_⟩
    simp [valueToGo, cdlpObjective]
  | succ k ih =>
    intro x
    obtain ⟨S, hSmem, hS⟩ := Finset.exists_mem_eq_sup' (allowedSets_nonempty N x)
      (fun S => ∑ j ∈ S, N.lam * N.P S j * (N.r j + valueToGo N k (x - fun i => N.A i j))
        + (N.lam * N.P0 S + 1 - N.lam) * valueToGo N k x)
    have hSal : Allowed N x S := by simpa [allowedSets] using hSmem
    choose tj htj using fun j => ih (x - fun i => N.A i j)
    obtain ⟨t0, ht0, ht0v⟩ := ih x
    set a : Fin n → ℝ := fun j => N.lam * N.P S j with ha
    set a0 : ℝ := N.lam * N.P0 S + 1 - N.lam with ha0
    have ha_nn : ∀ j, 0 ≤ a j := fun j => mul_nonneg N.lam_nonneg (N.P_nonneg _ _)
    have hP0 : 0 ≤ N.P0 S := by
      have := N.sum_P_le_one S
      unfold ChoiceNetwork.P0; linarith
    have ha0_nn : 0 ≤ a0 := by
      have := N.lam_le_one
      have := mul_nonneg N.lam_nonneg hP0
      rw [ha0]; linarith
    have hsum : ∑ j ∈ S, a j + a0 = 1 := by
      rw [ha0, ← Finset.mul_sum]
      unfold ChoiceNetwork.P0; ring
    set t : Finset (Fin n) → ℝ := fun S' =>
      ∑ j ∈ S, a j * tj j S' + a0 * t0 S' + if S' = S then 1 else 0 with ht
    have hnn : ∀ S', 0 ≤ t S' := by
      intro S'
      have h1 : 0 ≤ ∑ j ∈ S, a j * tj j S' :=
        Finset.sum_nonneg fun j _ => mul_nonneg (ha_nn j) ((htj j).1.1 S')
      have h2 : 0 ≤ a0 * t0 S' := mul_nonneg ha0_nn (ht0.1 S')
      have h3 : (0:ℝ) ≤ if S' = S then 1 else 0 := by split_ifs <;> norm_num
      simp only [ht]; linarith
    refine ⟨t, ⟨hnn, ?_, ?_⟩, ?_⟩
    · intro i
      have e := lin_comb S a a0 tj t0 (fun S' => N.lam * N.Q S' i)
      simp only [ht]
      rw [e]
      have h1 : ∀ j ∈ S, a j * (∑ S' : Finset (Fin n), N.lam * N.Q S' i * tj j S')
          ≤ a j * ((x i : ℝ) - N.A i j) := by
        intro j hj
        refine mul_le_mul_of_nonneg_left ?_ (ha_nn j)
        have := (htj j).1.2.1 i
        have hle : N.A i j ≤ x i := hSal j hj i
        simpa [Nat.cast_sub hle] using this
      have h2 := mul_le_mul_of_nonneg_left (ht0.2.1 i) ha0_nn
      have h3 := Finset.sum_le_sum h1
      have hQ : N.lam * N.Q S i = ∑ j ∈ S, a j * (N.A i j : ℝ) := by
        unfold ChoiceNetwork.Q
        rw [Finset.mul_sum]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun j _ => by simp only [ha]; ring
        · intro j _ hj; simp [N.P_eq_zero_of_not_mem S j hj]
      have h4 : ∑ j ∈ S, a j * ((x i : ℝ) - N.A i j)
          = (∑ j ∈ S, a j) * x i - ∑ j ∈ S, a j * (N.A i j : ℝ) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have : (∑ j ∈ S, a j) * x i + a0 * x i = x i := by
        rw [← add_mul, hsum, one_mul]
      nlinarith [hQ]
    · have e := lin_comb S a a0 tj t0 (fun _ => 1)
      simp only [ht]
      simp only [one_mul] at e
      rw [e]
      have h1 : ∀ j ∈ S, a j * (∑ S' : Finset (Fin n), tj j S') ≤ a j * (k : ℝ) :=
        fun j _ => mul_le_mul_of_nonneg_left (by simpa using (htj j).1.2.2) (ha_nn j)
      have h3 := Finset.sum_le_sum h1
      have h2 := mul_le_mul_of_nonneg_left (by simpa using ht0.2.2) ha0_nn
      have : (∑ j ∈ S, a j) * (k:ℝ) + a0 * k = k := by
        rw [← add_mul, hsum, one_mul]
      rw [← Finset.sum_mul] at h3
      push_cast
      linarith
    · have e := lin_comb S a a0 tj t0 (fun S' => N.lam * N.R S')
      unfold cdlpObjective
      simp only [ht]
      rw [show valueToGo N (k+1) x = _ from by
        show (allowedSets N x).sup' _ _ = _
        rw [hS]]
      have e2 : ∑ S' : Finset (Fin n), N.lam * N.R S' * (∑ j ∈ S, a j * tj j S' + a0 * t0 S' + if S' = S then 1 else 0)
        = ∑ j ∈ S, a j * cdlpObjective N (tj j) + a0 * cdlpObjective N t0 + N.lam * N.R S := e
      rw [e2]
      have h1 : ∀ j ∈ S, a j * valueToGo N k (x - fun i => N.A i j) ≤ a j * cdlpObjective N (tj j) :=
        fun j _ => mul_le_mul_of_nonneg_left (htj j).2 (ha_nn j)
      have h3 := Finset.sum_le_sum h1
      have h2 := mul_le_mul_of_nonneg_left ht0v ha0_nn
      have hR : N.lam * N.R S = ∑ j ∈ S, a j * N.r j := by
        unfold ChoiceNetwork.R
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [ha]; ring
      have hexp : ∑ j ∈ S, N.lam * N.P S j * (N.r j + valueToGo N k (x - fun i => N.A i j))
          = ∑ j ∈ S, a j * N.r j + ∑ j ∈ S, a j * valueToGo N k (x - fun i => N.A i j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [ha]; ring
      rw [hexp, hR]
      linarith

theorem main {m n : ℕ} (N : ChoiceNetwork m n) (c : Fin m → ℕ) (T : ℕ) :
    dpValue N c T ≤ cdlpValue N c T := by
  obtain ⟨t, ht, hv⟩ := key N T c
  unfold dpValue cdlpValue
  refine le_trans hv (le_csSup ?_ ⟨t, ht, rfl⟩)
  refine ⟨∑ S : Finset (Fin n), |N.lam * N.R S| * T, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  unfold cdlpObjective
  refine Finset.sum_le_sum fun S _ => ?_
  have hS : u S ≤ T := le_trans
    (Finset.single_le_sum (fun S' _ => hu.1 S') (Finset.mem_univ S)) hu.2.2
  calc N.lam * N.R S * u S ≤ |N.lam * N.R S| * u S :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (hu.1 S)
    _ ≤ |N.lam * N.R S| * T := mul_le_mul_of_nonneg_left hS (abs_nonneg _)

end ChoiceCDLP.Asymptotic

theorem solution {m n : ℕ} (N : ChoiceCDLP.Asymptotic.ChoiceNetwork m n) (c : Fin m → ℕ) (T : ℕ) :
    ChoiceCDLP.Asymptotic.dpValue N c T ≤ ChoiceCDLP.Asymptotic.cdlpValue N c T :=
  ChoiceCDLP.Asymptotic.main N c T
