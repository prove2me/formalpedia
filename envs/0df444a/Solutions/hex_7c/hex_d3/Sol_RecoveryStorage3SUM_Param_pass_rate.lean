-- Prove2me | solution 1 for RecoveryStorage3SUM.Param.pass_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:20:38.170652+00:00
-- url     : https://prove2.me/submissions/23b204f3-f0ca-4501-a3be-859ad88da30e

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param
import Theorems.hex_d5.hex_84.Thm_RecoveryStorage3SUM_Adaptive_balancedSpace_nonempty

set_option autoImplicit false

namespace RS3_PA_pass_rate
open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param

/-- Counting the attempts whose `k`-th partition is bad: the coordinate-`k` marginal. -/
lemma card_coord {α β : Type*} [DecidableEq β] (S1 : Finset α) (S2 : Finset β) (K : ℕ) (k : Fin K)
    (E : α → β → Prop) [∀ a b, Decidable (E a b)] :
    ((S1 ×ˢ Fintype.piFinset (fun _ : Fin K => S2)).filter (fun x => E x.1 (x.2 k))).card =
      S2.card ^ (K - 1) * ((S1 ×ˢ S2).filter (fun y => E y.1 y.2)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_product, Finset.sum_product,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_piFinset_apply (fun b => if E a b then 1 else 0) S2 k]
  simp [smul_eq_mul]

lemma primeSpaceP_nonempty (Rp : ℕ) (hP : 2 ≤ Rp) : (primeSpaceP Rp).Nonempty := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (Rp - 1) (by omega)
  refine ⟨p, ?_⟩
  unfold primeSpaceP
  simp only [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨by omega, by omega⟩, hp⟩

theorem main (A B R : Finset ℤ) (Rp θ K L : ℕ) (M : ℝ) (hRp : 2 ≤ Rp) (hL : 1 ≤ L)
    (hθ : 0 < θ)
    (hM : unifAvg (primeSpaceP Rp ×ˢ balancedSpace A L) (fun x => (squaredLoad B R x.1 x.2 : ℝ)) ≤ M)
    (hKM : 2 * (K : ℝ) * M ≤ θ) :
    (passingAttemptsP A B R Rp θ K L).Nonempty ∧
      ((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) := by
  classical
  set S1 := primeSpaceP Rp with hS1def
  set S2 := balancedSpace A L with hS2def
  set T : ℝ := (θ : ℝ) with hTdef
  have hTpos : 0 < T := by rw [hTdef]; exact_mod_cast hθ
  have hS2ne : S2.Nonempty := balancedSpace_nonempty A L hL
  have hS1ne : S1.Nonempty := primeSpaceP_nonempty Rp hRp
  -- Markov for a single partition
  set Bad := (S1 ×ˢ S2).filter (fun y => T < (squaredLoad B R y.1 y.2 : ℝ)) with hBaddef
  have hprodpos : (0 : ℝ) < ((S1 ×ˢ S2).card : ℝ) := by
    exact_mod_cast (hS1ne.product hS2ne).card_pos
  have hsum : ∑ y ∈ S1 ×ˢ S2, (squaredLoad B R y.1 y.2 : ℝ) ≤ M * ((S1 ×ˢ S2).card : ℝ) := by
    unfold unifAvg at hM
    rwa [div_le_iff₀ hprodpos] at hM
  have hBad : (Bad.card : ℝ) * T ≤ ∑ y ∈ S1 ×ˢ S2, (squaredLoad B R y.1 y.2 : ℝ) := by
    calc (Bad.card : ℝ) * T = ∑ y ∈ Bad, T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Bad, (squaredLoad B R y.1 y.2 : ℝ) := by
          apply Finset.sum_le_sum; intro y hy
          exact (Finset.mem_filter.1 hy).2.le
      _ ≤ ∑ y ∈ S1 ×ˢ S2, (squaredLoad B R y.1 y.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
  have hBad2 : (Bad.card : ℝ) * T ≤ M * ((S1 ×ˢ S2).card : ℝ) := hBad.trans hsum
  -- the attempt space
  set X := attemptSpaceP A Rp K L with hXdef
  have hXeq : X = S1 ×ˢ Fintype.piFinset (fun _ : Fin K => S2) := rfl
  have hXcard : X.card = S1.card * S2.card ^ K := by
    rw [hXeq, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    rw [hXcard]; push_cast
    exact mul_pos (by exact_mod_cast hS1ne.card_pos) (pow_pos (by exact_mod_cast hS2ne.card_pos) _)
  -- failing attempts
  set Fail := X.filter (fun x => ¬ LoadCheckP B R θ x) with hFaildef
  have hFsub : Fail ⊆ Finset.univ.biUnion (fun k : Fin K =>
      X.filter (fun x => T < (squaredLoad B R x.1 (x.2 k) : ℝ))) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxX, hxL⟩ := hx
    unfold LoadCheckP at hxL
    push Not at hxL
    obtain ⟨k, hk⟩ := hxL
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ _, Finset.mem_filter.2 ⟨hxX, ?_⟩⟩
    rw [hTdef]; exact_mod_cast hk
  have hFcard : Fail.card ≤ K * (S2.card ^ (K - 1) * Bad.card) := by
    calc Fail.card ≤ _ := Finset.card_le_card hFsub
      _ ≤ ∑ k : Fin K, (X.filter (fun x => T < (squaredLoad B R x.1 (x.2 k) : ℝ))).card :=
          Finset.card_biUnion_le
      _ = ∑ _k : Fin K, S2.card ^ (K - 1) * Bad.card := by
          apply Finset.sum_congr rfl; intro k _
          rw [hXeq]
          exact card_coord S1 S2 K k (fun p π => T < (squaredLoad B R p π : ℝ))
      _ = K * (S2.card ^ (K - 1) * Bad.card) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hFreal : (Fail.card : ℝ) * T ≤ (K : ℝ) * M * (X.card : ℝ) := by
    have h1 : (Fail.card : ℝ) ≤ (K : ℝ) * ((S2.card : ℝ) ^ (K - 1) * (Bad.card : ℝ)) := by
      exact_mod_cast hFcard
    have hpow : (K : ℝ) * (S2.card : ℝ) ^ (K - 1) * (S2.card : ℝ) =
        (K : ℝ) * (S2.card : ℝ) ^ K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · simp [h]
      · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h]
    have hXr : (X.card : ℝ) = (S1.card : ℝ) * (S2.card : ℝ) ^ K := by rw [hXcard]; push_cast; ring
    have hPr : ((S1 ×ˢ S2).card : ℝ) = (S1.card : ℝ) * (S2.card : ℝ) := by
      rw [Finset.card_product]; push_cast; ring
    have hq : 0 ≤ (K : ℝ) * (S2.card : ℝ) ^ (K - 1) := by positivity
    have h2 := mul_le_mul_of_nonneg_left (hPr ▸ hBad2) hq
    calc (Fail.card : ℝ) * T
        ≤ (K : ℝ) * ((S2.card : ℝ) ^ (K - 1) * (Bad.card : ℝ)) * T :=
          mul_le_mul_of_nonneg_right h1 hTpos.le
      _ = (K : ℝ) * (S2.card : ℝ) ^ (K - 1) * ((Bad.card : ℝ) * T) := by ring
      _ ≤ (K : ℝ) * (S2.card : ℝ) ^ (K - 1) * (M * ((S1.card : ℝ) * (S2.card : ℝ))) := h2
      _ = M * (S1.card : ℝ) * ((K : ℝ) * (S2.card : ℝ) ^ (K - 1) * (S2.card : ℝ)) := by ring
      _ = (K : ℝ) * M * (X.card : ℝ) := by rw [hpow, hXr]; ring
  have hFhalf : (Fail.card : ℝ) ≤ (X.card : ℝ) / 2 := by
    have h1 : (K : ℝ) * M * (X.card : ℝ) ≤ T / 2 * (X.card : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hXpos.le
      rw [hTdef]; linarith
    have : (Fail.card : ℝ) * T ≤ (X.card : ℝ) / 2 * T := by linarith
    exact le_of_mul_le_mul_right this hTpos
  have hsplit : (passingAttemptsP A B R Rp θ K L).card + Fail.card = X.card := by
    unfold passingAttemptsP
    rw [hFaildef]
    convert Finset.card_filter_add_card_filter_not (s := X) (fun x => LoadCheckP B R θ x)
  have hsplitR : ((passingAttemptsP A B R Rp θ K L).card : ℝ) + (Fail.card : ℝ) = (X.card : ℝ) := by
    exact_mod_cast hsplit
  have hfinal : (X.card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) := by linarith
  refine ⟨?_, hfinal⟩
  rw [← Finset.card_pos]
  have : (0 : ℝ) < ((passingAttemptsP A B R Rp θ K L).card : ℝ) := by linarith
  exact_mod_cast this

end RS3_PA_pass_rate

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param in
theorem solution (A B R : Finset ℤ) (Rp θ K L : ℕ) (M : ℝ) (hRp : 2 ≤ Rp) (hL : 1 ≤ L)
    (hθ : 0 < θ)
    (hM : unifAvg (primeSpaceP Rp ×ˢ balancedSpace A L) (fun x => (squaredLoad B R x.1 x.2 : ℝ)) ≤ M)
    (hKM : 2 * (K : ℝ) * M ≤ θ) :
    (passingAttemptsP A B R Rp θ K L).Nonempty ∧
      ((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) :=
  RS3_PA_pass_rate.main A B R Rp θ K L M hRp hL hθ hM hKM
