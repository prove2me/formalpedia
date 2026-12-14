-- Prove2me | solution 1 for CopylessCRA.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:38:21.524145+00:00
-- url     : https://prove2.me/submissions/51aeb8f3-2296-4f64-bba4-9e18230fb4f5

import Mathlib
import Definitions.hex_6b.hex_13.Def_CopylessCRA_zariskiClosure

open CopylessCRA

namespace P2M_4cf8b428

open Polynomial

lemma nil_pow_card {d : ℕ} (N : Matrix (Fin d) (Fin d) ℚ) (hN : IsNilpotent N) : N ^ d = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN
  have h2 : N.charpoly = X ^ (Fintype.card (Fin d)) := sub_eq_zero.mp h.eq_zero
  have h3 := Matrix.aeval_self_charpoly N
  rw [h2] at h3
  simpa using h3

noncomputable def P (d : ℕ) (a : ℚ) : ℚ[X] := ∑ j ∈ Finset.range d, C (Ring.choose a j) * X ^ j

lemma coeff_P (d : ℕ) (a : ℚ) (n : ℕ) :
    (P d a).coeff n = if n < d then Ring.choose a n else 0 := by
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp [Finset.mem_range]

lemma P_mul_dvd (d : ℕ) (a b : ℚ) : X ^ d ∣ P d a * P d b - P d (a + b) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul, coeff_P, if_pos hn,
    Ring.add_choose_eq n (Commute.all a b), sub_eq_zero]
  refine Finset.sum_congr rfl (fun ij hij => ?_)
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [coeff_P, coeff_P, if_pos (by omega), if_pos (by omega)]

lemma P_one_dvd (d : ℕ) : X ^ d ∣ P d 1 - (1 + X) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  rw [Polynomial.coeff_sub, coeff_P, if_pos hn, sub_eq_zero]
  have : (Ring.choose (1 : ℚ) n) = (Nat.choose 1 n : ℚ) := by
    have := Ring.choose_natCast (R := ℚ) 1 n
    simpa using this
  rw [this]
  rcases n with _ | _ | n
  · simp
  · simp [Polynomial.coeff_one]
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma aeval_eq_of_dvd {R : Type*} [Ring R] [Algebra ℚ R] {d : ℕ} (M : R) (hM : M ^ d = 0)
    (Q Q' : ℚ[X]) (h : X ^ d ∣ Q - Q') : aeval M Q = aeval M Q' := by
  obtain ⟨q, hq⟩ := h
  have : aeval M (Q - Q') = 0 := by
    rw [hq, map_mul, map_pow, aeval_X, hM, zero_mul]
  rw [map_sub, sub_eq_zero] at this
  exact this

lemma aeval_P {R : Type*} [Ring R] [Algebra ℚ R] (d : ℕ) (a : ℚ) (M : R) :
    aeval M (P d a) = ∑ j ∈ Finset.range d, Ring.choose a j • M ^ j := by
  simp [P, map_sum, Algebra.smul_def]

lemma E_pow {R : Type*} [Ring R] [Algebra ℚ R] {d : ℕ} (M : R) (hM : M ^ d = 0) (a : ℚ)
    (t : ℕ) (ht : 1 ≤ t) :
    (aeval M (P d a)) ^ t = aeval M (P d (t * a)) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ, ih, ← map_mul, aeval_eq_of_dvd M hM _ _ (P_mul_dvd d _ _)]
    congr 2
    push_cast
    ring

lemma comm_aeval {R : Type*} [Ring R] [Algebra ℚ R] (A M : R) (h : Commute A M) (p : ℚ[X]) :
    Commute A (aeval M p) :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute
    (Polynomial.aeval_mem_adjoin_singleton ℚ M) h

lemma unip_pow {R : Type*} [Ring R] (x : R) (hx : IsNilpotent (x - 1)) (n : ℕ) :
    IsNilpotent (x ^ n - 1) := by
  rw [← geom_sum_mul x n]
  apply Commute.isNilpotent_mul_left _ hx
  exact Commute.sum_left _ _ _ (fun i _ =>
    Commute.pow_left (Commute.sub_right (Commute.refl x) (Commute.one_right x)) i)

lemma unip_root_unique {R : Type*} [Ring R] [Algebra ℚ R] (u v : R)
    (hu : IsNilpotent (u - 1)) (hv : IsNilpotent (v - 1)) (huv : Commute u v) (t : ℕ)
    (ht : 1 ≤ t) (h : u ^ t = v ^ t) : u = v := by
  set S := ∑ i ∈ Finset.range t, u ^ i * v ^ (t - 1 - i) with hS
  have hSuv : S * (u - v) = 0 := by rw [hS, huv.geom_sum₂_mul t, h, sub_self]
  have hSt : S = (t : R) + ∑ i ∈ Finset.range t, (u ^ i * v ^ (t - 1 - i) - 1) := by
    rw [Finset.sum_sub_distrib]
    simp [hS]
  have hnil : IsNilpotent (∑ i ∈ Finset.range t, (u ^ i * v ^ (t - 1 - i) - 1)) := by
    apply Commute.isNilpotent_sum
    · intro i _
      have e : u ^ i * v ^ (t - 1 - i) - 1 =
          (u ^ i - 1) * v ^ (t - 1 - i) + (v ^ (t - 1 - i) - 1) := by noncomm_ring
      rw [e]
      have c1 : Commute (u ^ i - 1) (v ^ (t - 1 - i)) :=
        (huv.pow_pow i _).sub_left (Commute.one_left _)
      have c2 : Commute (v ^ (t - 1 - i)) (v ^ (t - 1 - i) - 1) :=
        (Commute.refl _).sub_right (Commute.one_right _)
      apply Commute.isNilpotent_add
      · exact (c1.sub_right (Commute.one_right _)).mul_left c2
      · exact Commute.isNilpotent_mul_right c1 (unip_pow u hu i)
      · exact unip_pow v hv _
    · intro i j _ _
      have c : Commute (u ^ i * v ^ (t - 1 - i)) (u ^ j * v ^ (t - 1 - j)) := by
        apply Commute.mul_left
        · exact ((Commute.refl u).pow_pow i j).mul_right (huv.pow_pow i _)
        · exact (huv.symm.pow_pow _ j).mul_right ((Commute.refl v).pow_pow _ _)
      exact (c.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  have htunit : IsUnit (t : R) := by
    rw [← map_natCast (algebraMap ℚ R)]
    have : (t : ℚ) ≠ 0 := by
      have : 0 < t := ht
      positivity
    exact (IsUnit.mk0 (t : ℚ) this).map _
  have hunit : IsUnit S := by
    rw [hSt]
    exact hnil.isUnit_add_left_of_commute htunit (Nat.commute_cast _ t)
  have := hunit.mul_right_eq_zero.mp hSuv
  exact sub_eq_zero.mp this

lemma part1 {d : ℕ} (t : ℕ) (ht : 1 ≤ t) (u : Matrix (Fin d) (Fin d) ℚ)
    (hu : IsNilpotent (u - 1)) :
    u = aeval (u ^ t - 1) (P d (1 / (t : ℚ))) := by
  set M := u ^ t - 1 with hMdef
  have hMnil : IsNilpotent M := unip_pow u hu t
  have hMd : M ^ d = 0 := nil_pow_card M hMnil
  set v := aeval M (P d (1 / (t : ℚ))) with hv
  have hvt : v ^ t = u ^ t := by
    rw [hv, E_pow M hMd _ t ht]
    have : (t : ℚ) * (1 / t) = 1 := by
      have : (t : ℚ) ≠ 0 := by
        have : 0 < t := ht
        positivity
      field_simp
    rw [this, aeval_eq_of_dvd M hMd _ _ (P_one_dvd d)]
    simp [hMdef]
  have hvunip : IsNilpotent (v - 1) := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      exact ⟨1, by ext i; exact i.elim0⟩
    · have hX : X ∣ P d (1 / (t : ℚ)) - 1 := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, coeff_P, if_pos hd,
          Ring.choose_zero_right, Polynomial.coeff_one_zero, sub_self]
      obtain ⟨q, hq⟩ := hX
      have : v - 1 = M * aeval M q := by
        rw [hv, ← map_one (aeval (R := ℚ) M), ← map_sub, hq, map_mul, aeval_X]
      rw [this]
      exact Commute.isNilpotent_mul_right (comm_aeval M M (Commute.refl M) q) hMnil
  have hcomm : Commute u v :=
    comm_aeval u M (((Commute.refl u).pow_right t).sub_right (Commute.one_right u)) _
  exact unip_root_unique u v hu hvunip hcomm t ht hvt.symm

end P2M_4cf8b428

theorem solution {d : ℕ} (t : ℕ) (ht : 1 ≤ t) :
    (∀ u : Matrix (Fin d) (Fin d) ℚ, IsUnipotent u →
      u = ∑ j ∈ Finset.range d, Ring.choose (1 / (t : ℚ)) j • (u ^ t - 1) ^ j ∧
      ∀ A : Matrix (Fin d) (Fin d) ℚ, Commute A (u ^ t) → Commute A u) ∧
    ∀ g gu : Matrix (Fin d) (Fin d) ℚ, IsUnit g → IsUnipotentJordanPart g gu →
      IsUnipotentJordanPart (g ^ t) (gu ^ t) ∧
      ∀ A : Matrix (Fin d) (Fin d) ℚ, Commute A (gu ^ t) → Commute A gu := by
  have key : ∀ u : Matrix (Fin d) (Fin d) ℚ, IsUnipotent u →
      u = ∑ j ∈ Finset.range d, Ring.choose (1 / (t : ℚ)) j • (u ^ t - 1) ^ j ∧
      ∀ A : Matrix (Fin d) (Fin d) ℚ, Commute A (u ^ t) → Commute A u := by
    intro u hu
    have h1 := P2M_4cf8b428.part1 t ht u hu
    refine ⟨?_, ?_⟩
    · rw [← P2M_4cf8b428.aeval_P]
      exact h1
    · intro A hA
      rw [h1]
      exact P2M_4cf8b428.comm_aeval A (u ^ t - 1) (hA.sub_right (Commute.one_right A)) _
  refine ⟨key, ?_⟩
  intro g gu _ hJ
  obtain ⟨s, hs, hunip, hc, hg⟩ := hJ
  refine ⟨⟨s ^ t, ?_, ?_, hc.pow_pow t t, ?_⟩, ?_⟩
  · rw [Matrix.toLin'_pow]
    exact hs.pow t
  · exact P2M_4cf8b428.unip_pow gu hunip t
  · rw [hg]
    exact hc.mul_pow t
  · intro A hA
    exact (key gu hunip).2 A hA
