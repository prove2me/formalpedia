-- Prove2me | solution 1 for TIEMaximin.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:48:23.124911+00:00
-- url     : https://prove2.me/submissions/6c0e5dac-f010-4f9f-81c5-b6a8a2a5b7b5

import Mathlib
import Definitions.hex_6b.hex_aa.Def_TIEMaximin_Shares

open Finset TIEMaximin

private lemma tps_set_bdd {n m : ℕ} (hn : 0 < n) (u : Fin m → ℝ) (z : ℝ)
    (hz : 1 / (n : ℝ) * ∑ g, min (u g) z = z) : z ≤ (∑ g, u g) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← hz, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => min_le_left _ _) hn'.le

private lemma tps_facts {n m : ℕ} (hn : 0 < n) (u : Fin m → ℝ) (hu : ∀ g, 0 ≤ u g) :
    1 / (n : ℝ) * ∑ g, min (u g) (tps n u) = tps n u ∧ 0 ≤ tps n u ∧
    ∀ z, 1 / (n : ℝ) * ∑ g, min (u g) z = z → z ≤ tps n u := by
  set S := {z : ℝ | 1 / (n : ℝ) * ∑ g, min (u g) z = z} with hS
  have htps : tps n u = sSup S := rfl
  have h0 : (0 : ℝ) ∈ S := by
    simp [hS, fun g => min_eq_right (hu g)]
  have hbdd : BddAbove S := ⟨(∑ g, u g) / (n : ℝ), fun z hz => tps_set_bdd hn u z hz⟩
  have hclosed : IsClosed S := by
    apply isClosed_eq
    · exact continuous_const.mul (continuous_finsetSum _ fun g _ =>
        continuous_const.min continuous_id)
    · exact continuous_id
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · rw [htps]; exact hclosed.csSup_mem ⟨0, h0⟩ hbdd
  · rw [htps]; exact le_csSup hbdd h0
  · rw [htps]; exact le_csSup hbdd hz

private lemma mu_le_tps {n m : ℕ} (hn : 0 < n) (u : Fin m → ℝ) (hu : ∀ g, 0 ≤ u g)
    (f : Fin m → Fin n) (μ : ℝ) (hμ : ∀ j, μ ≤ ∑ g ∈ univ.filter (fun g => f g = j), u g) :
    μ ≤ tps n u := by
  obtain ⟨_, htps0, htpsmax⟩ := tps_facts hn u hu
  rcases lt_or_ge μ 0 with hneg | hμ0
  · linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbundle : ∀ j, μ ≤ ∑ g ∈ univ.filter (fun g => f g = j), min (u g) μ := by
    intro j
    by_cases hex : ∃ g ∈ univ.filter (fun g => f g = j), μ ≤ u g
    · obtain ⟨g, hg, hug⟩ := hex
      calc μ = min (u g) μ := (min_eq_right hug).symm
        _ ≤ _ := Finset.single_le_sum (fun x _ => le_min (hu x) hμ0) hg
    · push Not at hex
      calc μ ≤ _ := hμ j
        _ = _ := Finset.sum_congr rfl fun g hg => (min_eq_left (hex g hg).le).symm
  have hsum : (n : ℝ) * μ ≤ ∑ g, min (u g) μ := by
    rw [← Finset.sum_fiberwise univ f (fun g => min (u g) μ)]
    calc (n : ℝ) * μ = ∑ _j : Fin n, μ := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => hbundle j
  set φ : ℝ → ℝ := fun z => 1 / (n : ℝ) * ∑ g, min (u g) z - z with hφ
  have hφc : Continuous φ := (continuous_const.mul (continuous_finsetSum _ fun g _ =>
    continuous_const.min continuous_id)).sub continuous_id
  set B := (∑ g, u g) / (n : ℝ) + 1
  have hφμ : 0 ≤ φ μ := by
    simp only [hφ, sub_nonneg]
    rw [one_div_mul_eq_div, le_div_iff₀ hn']; linarith
  have hφB : φ B ≤ 0 := by
    have : 1 / (n : ℝ) * ∑ g, min (u g) B ≤ (∑ g, u g) / (n : ℝ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => min_le_left _ _) hn'.le
    simp only [hφ, B]; linarith
  have hμB : μ ≤ B := by
    have : 1 / (n : ℝ) * ∑ g, min (u g) μ ≤ (∑ g, u g) / (n : ℝ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => min_le_left _ _) hn'.le
    simp only [hφ] at hφμ; simp only [B]; linarith
  obtain ⟨z, ⟨hz1, _⟩, hz⟩ :=
    intermediate_value_Icc' hμB hφc.continuousOn ⟨hφB, hφμ⟩
  have : 1 / (n : ℝ) * ∑ g, min (u g) z = z := by simp only [hφ] at hz; linarith
  exact hz1.trans (htpsmax z this)

theorem solution {n m : ℕ} (hn : 0 < n) (u : Fin m → ℝ) (hu : ∀ g, 0 ≤ u g) :
    mmsOf n u ≤ tps n u ∧ tps n u ≤ (∑ g, u g) / (n : ℝ) ∧
    IsGreatest {t : ℝ | 0 ≤ t ∧ 1 / (n : ℝ) * ∑ g, min (u g) t = t} (tps n u) := by
  obtain ⟨hfix, h0, hmax⟩ := tps_facts hn u hu
  refine ⟨?_, tps_set_bdd hn u _ hfix, ⟨⟨h0, hfix⟩, fun t ht => hmax t ht.2⟩⟩
  have : NeZero n := ⟨hn.ne'⟩
  unfold mmsOf LittleCharity.MMS.mms
  apply ciSup_le
  intro f
  apply mu_le_tps hn u hu f
  intro j
  exact ciInf_le (Finite.bddBelow_range _) j
