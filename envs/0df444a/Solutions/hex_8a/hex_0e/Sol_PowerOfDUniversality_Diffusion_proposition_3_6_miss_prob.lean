-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_3_6_miss_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:31:39.796198+00:00
-- url     : https://prove2.me/submissions/f5af6386-fac2-4f9c-a971-254ede0b4ab0

import Mathlib
import Definitions.hex_22.hex_45.Def_PowerOfDUniversality_Diffusion_System

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.MarkLawAux

open PowerOfDUniversality.Diffusion

lemma descFactorial_mul_pow_le (m N : ℕ) (hmN : m ≤ N) (d : ℕ) :
    m.descFactorial d * N ^ d ≤ N.descFactorial d * m ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h2 : (m - d) * N ≤ (N - d) * m := by
      rcases le_or_gt m d with h | h
      · rw [Nat.sub_eq_zero_of_le h]; simp
      · have : (m - d) * N + d * N = m * N := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h.le]
        have h' : (N - d) * m + d * m = N * m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have : d * m ≤ d * N := Nat.mul_le_mul_left d hmN
        nlinarith
    calc (m - d) * m.descFactorial d * (N ^ d * N)
        = (m.descFactorial d * N ^ d) * ((m - d) * N) := by ring
      _ ≤ (N.descFactorial d * m ^ d) * ((N - d) * m) := Nat.mul_le_mul ih h2
      _ = (N - d) * N.descFactorial d * (m ^ d * m) := by ring

lemma choose_ratio_le (m N d : ℕ) (hmN : m ≤ N) (hdN : d ≤ N) (hN : 0 < N) :
    (m.choose d : ℝ) / N.choose d ≤ ((m : ℝ) / N) ^ d := by
  have hc : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  rw [div_pow, div_le_div_iff₀ hc (by positivity)]
  have h1 := descFactorial_mul_pow_le m N hmN d
  have hm := Nat.descFactorial_eq_factorial_mul_choose m d
  have hN' := Nat.descFactorial_eq_factorial_mul_choose N d
  rw [hm, hN'] at h1
  have hf : 0 < d.factorial := Nat.factorial_pos d
  have h2 : m.choose d * N ^ d ≤ N.choose d * m ^ d := by
    have : d.factorial * (m.choose d * N ^ d) ≤ d.factorial * (N.choose d * m ^ d) := by
      calc d.factorial * (m.choose d * N ^ d) = d.factorial * m.choose d * N ^ d := by ring
        _ ≤ d.factorial * N.choose d * m ^ d := h1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this hf
  have h3 : ((m.choose d * N ^ d : ℕ) : ℝ) ≤ ((N.choose d * m ^ d : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  linarith

end PowerOfDUniversality.Diffusion.MarkLawAux

open PowerOfDUniversality.Diffusion PowerOfDUniversality.Diffusion.MarkLawAux

theorem solution (N d n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (hn : n ≤ N) :
    markLaw N d lam {m | m.arrival = true ∧ n + 1 < jsqdPosition m} ≤
      ENNReal.ofReal (lam / (lam + N) * (1 - (n : ℝ) / N) ^ d) := by
  have hN : 0 < N := by omega
  set A : Set Mark := {m | m.arrival = true ∧ n + 1 < jsqdPosition m} with hA
  have hmeasA : MeasurableSet A := MeasurableSpace.measurableSet_top
  unfold markLaw
  rw [Measure.add_apply]
  -- departures contribute nothing
  have hdep : (∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal (1 / (lam + N)) •
      Measure.dirac (⟨false, ∅, k⟩ : Mark)) A = 0 := by
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [Measure.smul_apply, Measure.dirac_apply' _ hmeasA, Set.indicator_of_notMem]
    · simp
    · simp [hA]
  rw [hdep, add_zero, Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [Measure.smul_apply, Measure.dirac_apply' _ hmeasA, smul_eq_mul]
  set c := ENNReal.ofReal (lam / (lam + N) / (N.choose d))
  -- the arrival marks in `A` are those with sample inside `[n+2, N]`
  have hsub : ((Finset.Icc 1 N).powersetCard d).filter (fun S => (⟨true, S, 1⟩ : Mark) ∈ A) ⊆
      (Finset.Icc (n + 2) N).powersetCard d := by
    intro S hS
    rw [Finset.mem_filter] at hS
    obtain ⟨hS, hmem⟩ := hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨fun x hx => ?_, hS.2⟩
    have hx1 := hS.1 hx
    rw [Finset.mem_Icc] at hx1 ⊢
    refine ⟨?_, hx1.2⟩
    have : jsqdPosition ⟨true, S, 1⟩ ≤ x := by
      unfold jsqdPosition
      exact Nat.sInf_le (by simpa using hx)
    have h2 := hmem.2
    omega
  have hsum : ∑ S ∈ (Finset.Icc 1 N).powersetCard d, c * A.indicator 1 (⟨true, S, 1⟩ : Mark) =
      c * (((Finset.Icc 1 N).powersetCard d).filter (fun S => (⟨true, S, 1⟩ : Mark) ∈ A)).card := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : (⟨true, S, 1⟩ : Mark) ∈ A
    · rw [Set.indicator_of_mem h, if_pos h]; simp
    · rw [Set.indicator_of_notMem h, if_neg h]; simp
  calc ∑ S ∈ (Finset.Icc 1 N).powersetCard d, c * A.indicator 1 (⟨true, S, 1⟩ : Mark)
      ≤ c * ((Finset.Icc (n + 2) N).powersetCard d).card := by
        rw [hsum]
        gcongr
    _ = ENNReal.ofReal (lam / (lam + N) * (((N - n - 1).choose d : ℝ) / N.choose d)) := by
        rw [Finset.card_powersetCard, Nat.card_Icc]
        rw [show N + 1 - (n + 2) = N - n - 1 by omega]
        rw [mul_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (lam / (lam + N) * (1 - (n : ℝ) / N) ^ d) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ((N - n - 1).choose d : ℝ) / N.choose d ≤ (((N - n - 1 : ℕ) : ℝ) / N) ^ d :=
              choose_ratio_le _ _ _ (by omega) hdN hN
          _ ≤ (1 - (n : ℝ) / N) ^ d := by
              apply pow_le_pow_left₀ (by positivity)
              have hNr : (0 : ℝ) < N := by exact_mod_cast hN
              rw [one_sub_div hNr.ne', div_le_div_iff_of_pos_right hNr]
              have : ((N - n - 1 : ℕ) : ℝ) ≤ ((N - n : ℕ) : ℝ) := by exact_mod_cast (by omega)
              have h2 : ((N - n : ℕ) : ℝ) = (N : ℝ) - n := by
                rw [Nat.cast_sub hn]
              linarith
