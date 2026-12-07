-- Prove2me | solution 1 for LowDepthPRF.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:58:28.642386+00:00
-- url     : https://prove2.me/submissions/ecb48df6-cc9e-4172-8e2d-a1470967283a

import Mathlib
import Definitions.hex_d8.hex_2a.Def_LowDepthPRF_Pseudorandom

open LowDepthPRF

theorem solution {K X Y : Type} [Fintype K] [Fintype Y] (H : K → X → Y) (hH : NWiseIndep H 2)
    (q : ℕ) (x : Fin q → X) (hx : Function.Injective x) :
    uprob (fun k : K => ¬ Function.Injective (fun i => H k (x i))) ≤
      (q : ℝ) ^ 2 / 2 * (1 / (Fintype.card Y : ℝ)) := by
  classical
  unfold uprob
  set N := Fintype.card K
  set M := Fintype.card Y
  have hRHS : 0 ≤ (q : ℝ) ^ 2 / 2 * (1 / (M : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN]; positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- pair collision count
  have pair : ∀ i j : Fin q, i ≠ j →
      ((Finset.univ.filter (fun k : K => H k (x i) = H k (x j))).card : ℝ) = N / M := by
    intro i j hij
    have hinj : Function.Injective ![x i, x j] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [hx.eq_iff, eq_comm]
    have key : ∀ y : Y, ((Finset.univ.filter
        (fun k : K => H k (x i) = y ∧ H k (x j) = y)).card : ℝ) = N / (M : ℝ) ^ 2 := by
      intro y
      have h := hH 2 le_rfl ![x i, x j] hinj ![y, y]
      unfold uprob at h
      have hM : (0 : ℝ) < M := by
        have : Nonempty Y := ⟨y⟩
        exact_mod_cast Fintype.card_pos
      rw [div_eq_iff (ne_of_gt hNr)] at h
      convert h using 1
      · congr 2; ext k; simp [Fin.forall_fin_two]
      · field_simp
        exact (div_self (by positivity)).symm
    have hM : (0 : ℝ) < M := by
      have : Nonempty K := Fintype.card_pos_iff.mp hN
      have : Nonempty Y := ⟨H (Classical.arbitrary K) (x i)⟩
      exact_mod_cast Fintype.card_pos
    have hsplit : (Finset.univ.filter (fun k : K => H k (x i) = H k (x j))).card
        = ∑ y : Y, (Finset.univ.filter (fun k : K => H k (x i) = y ∧ H k (x j) = y)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun k => H k (x i)) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2 ▸ rfl⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
    rw [hsplit]; push_cast
    simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  -- union bound
  have hsub : Finset.univ.filter (fun k : K => ¬ Function.Injective (fun i => H k (x i))) ⊆
      Finset.univ.biUnion (fun j : Fin q => (Finset.Iio j).biUnion
        (fun i => Finset.univ.filter (fun k : K => H k (x i) = H k (x j)))) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective, not_forall] at hk
    obtain ⟨a, b, hab, hne⟩ := hk
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Iio, Finset.mem_filter]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨b, a, h, hab⟩
    · exact ⟨a, b, h, hab.symm⟩
  have hcard : ((Finset.univ.filter
      (fun k : K => ¬ Function.Injective (fun i => H k (x i)))).card : ℝ) ≤
      ∑ j : Fin q, ((j : ℕ) : ℝ) * (N / M) := by
    calc _ ≤ (((Finset.univ.biUnion (fun j : Fin q => (Finset.Iio j).biUnion
            (fun i => Finset.univ.filter (fun k : K => H k (x i) = H k (x j)))))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ j : Fin q, (((Finset.Iio j).biUnion
            (fun i => Finset.univ.filter (fun k : K => H k (x i) = H k (x j)))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j : Fin q, ∑ i ∈ Finset.Iio j,
            ((Finset.univ.filter (fun k : K => H k (x i) = H k (x j))).card : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ j : Fin q, ((j : ℕ) : ℝ) * (N / M) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_congr rfl fun i hi => pair i j (ne_of_lt (Finset.mem_Iio.mp hi))]
          simp [Fin.card_Iio]
  have hsum : ∑ j : Fin q, ((j : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 / 2 := by
    have h1 : ∑ j : Fin q, ((j : ℕ) : ℝ) = ((∑ j ∈ Finset.range q, j : ℕ) : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ((j : ℕ) : ℝ))]; push_cast; rfl
    have h2 := Finset.sum_range_id_mul_two q
    rw [h1]
    have h3 : ((∑ j ∈ Finset.range q, j : ℕ) : ℝ) * 2 = (q : ℝ) * (q - 1 : ℕ) := by
      exact_mod_cast h2
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simp
    · have : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub hq]; simp
      rw [this] at h3; nlinarith
  rw [← Finset.sum_mul] at hcard
  rw [div_le_iff₀ hNr]
  have fin : ((Finset.univ.filter
      (fun k : K => ¬ Function.Injective (fun i => H k (x i)))).card : ℝ) ≤
      (q : ℝ) ^ 2 / 2 * (1 / (M : ℝ)) * N := by
    calc _ ≤ _ := hcard
      _ ≤ (q : ℝ) ^ 2 / 2 * (N / M) := by
          apply mul_le_mul_of_nonneg_right hsum; positivity
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) fin
  congr 2; ext k; simp
