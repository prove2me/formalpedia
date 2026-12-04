-- Prove2me | solution 1 for StationaryBwK.scaled_distribution_budget
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:49:32.755999+00:00
-- url     : https://prove2.me/submissions/e1c644c4-2ba2-4ee7-add8-295a919db3be

import Mathlib
import Definitions.hex_f0.hex_41.Def_StationaryBwK_Benchmark
import Definitions.hex_45.hex_e4.Def_StationaryBwK_StationarySeq

open StationaryBwK

theorem solution {d K : ℕ} (T : ℕ) (B : ℝ) (hT : 1 ≤ T) (hB : 0 < B)
    (hBT : B ≤ T) (σc : ℝ) (hσc₀ : 0 ≤ σc) (hσc₁ : σc ≤ 1) (a₀ : Fin K)
    (r : ℕ → Fin K → ℝ) (c : ℕ → Fin d → Fin K → ℝ)
    (hc01 : ∀ t ∈ Finset.Icc 1 T, ∀ i a, c t i a ∈ Set.Icc (0 : ℝ) 1)
    (hc₀ : ∀ t ∈ Finset.Icc 1 T, ∀ i, c t i a₀ = 0)
    (hc : ∀ (i : Fin d) (a : Fin K), IsStationarySeq σc T (fun t => c t i a))
    (Ts : ℕ) (p : Fin K → ℝ) (hopt : IsOptFDSolution T B r c Ts p) :
    mixNull (max (B / T) (σc * ((Ts : ℝ) / T))) p a₀ ∈ stdSimplex ℝ (Fin K) ∧
      ∀ i : Fin d, ∀ t ∈ Finset.Icc 1 T,
        expect (mixNull (max (B / T) (σc * ((Ts : ℝ) / T))) p a₀) (fun a => c t i a) ≤ B / T := by
  obtain ⟨hTs, ⟨hp0, hp1⟩, hfeas, _⟩ := hopt
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hTsT : (Ts : ℝ) ≤ T := by exact_mod_cast (Finset.mem_Icc.mp hTs).2
  have hTs0 : (0 : ℝ) ≤ Ts := Nat.cast_nonneg Ts
  obtain ⟨q, hq⟩ : ∃ q, q = max (B / T) (σc * ((Ts : ℝ) / T)) := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 ≤ q := by rw [hq]; exact le_max_of_le_left (by positivity)
  have hq1 : q ≤ 1 := by
    rw [hq]
    refine max_le ((div_le_one hTpos).mpr hBT) ?_
    have h1 : (Ts : ℝ) / T ≤ 1 := (div_le_one hTpos).mpr hTsT
    have h2 : 0 ≤ (Ts : ℝ) / T := by positivity
    nlinarith
  refine ⟨⟨fun a => ?_, ?_⟩, fun i t ht => ?_⟩
  · unfold mixNull
    have := mul_nonneg hq0 (hp0 a)
    split_ifs <;> linarith
  · simp only [mixNull]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp1]
    simp
  · have hE : expect (mixNull q p a₀) (fun a => c t i a) = q * expect p (fun a => c t i a) := by
      simp only [expect, mixNull]
      have h : ∀ a, (q * p a + if a = a₀ then 1 - q else 0) * c t i a = q * (p a * c t i a) := by
        intro a
        split_ifs with h
        · rw [h, hc₀ t ht i]; ring
        · ring
      simp only [h]
      rw [Finset.mul_sum]
    rw [hE]
    obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun s => expect p (fun a => c s i a) := ⟨_, rfl⟩
    have het : expect p (fun a => c t i a) = e t := by rw [he]
    rw [het]
    have he0 : 0 ≤ e t := by
      rw [he]
      exact Finset.sum_nonneg (fun a _ => mul_nonneg (hp0 a) (hc01 t ht i a).1)
    have he1 : e t ≤ 1 := by
      rw [he, ← hp1]
      refine Finset.sum_le_sum (fun a _ => ?_)
      have := mul_le_mul_of_nonneg_left (hc01 t ht i a).2 (hp0 a)
      linarith
    have hstat : ∀ t' ∈ Finset.Icc 1 T, σc * e t ≤ e t' := by
      intro t' ht'
      rw [he]
      show σc * expect p (fun a => c t i a) ≤ expect p (fun a => c t' i a)
      unfold expect
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun a _ => ?_)
      have := mul_le_mul_of_nonneg_left (hc i a t ht t' ht') (hp0 a)
      linarith
    have hsumB : (Ts : ℝ) * (σc * e t) ≤ B := by
      have h1 : ∑ t' ∈ Finset.Icc 1 Ts, σc * e t ≤ ∑ t' ∈ Finset.Icc 1 Ts, e t' := by
        refine Finset.sum_le_sum (fun t' ht' => hstat t' ?_)
        have := Finset.mem_Icc.mp ht'
        have := (Finset.mem_Icc.mp hTs).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2 : ∑ t' ∈ Finset.Icc 1 Ts, e t' ≤ B := by
        rw [he]
        exact hfeas i
      rw [Finset.sum_const, Nat.card_Icc] at h1
      simp at h1
      linarith
    rcases le_total (B / T) (σc * ((Ts : ℝ) / T)) with h | h
    · rw [hq, max_eq_right h]
      have e1 : σc * ((Ts : ℝ) / T) * e t = ((Ts : ℝ) * (σc * e t)) / T := by ring
      rw [e1]
      exact div_le_div_of_nonneg_right hsumB hTpos.le
    · rw [hq, max_eq_left h]
      have : 0 ≤ B / T := by positivity
      nlinarith
