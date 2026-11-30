-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.iterated_rate_one_respect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:59:58.434787+00:00
-- url     : https://prove2.me/submissions/70fec768-9735-431b-855e-586dfdc0bac9

import Mathlib
import Theorems.hex_91.hex_53.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction_rate
import Theorems.hex_0d.hex_e3.Thm_DirectedGlobalMincut_Sampling_tree_card
import Theorems.hex_ad.hex_a5.Thm_DirectedGlobalMincut_Sampling_one_respect_of_expected_crossings

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (1 - α) * incidence T e + α * q e)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n)) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
        ∑ e ∈ G.enteringArcs S, q e + (1 - α) ^ t * ((n : ℝ) - 1) ∧
    (IsRootedCut r S →
      2 - ∑ e ∈ G.enteringArcs S, q e - (1 - α) ^ t * ((n : ℝ) - 1) ≤
        ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
          (if OneRespects G T S then 1 else 0)) := by
  set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  have hR := iterated_marginal_contraction_rate G r q α hα1 κ hκT hκE T₀ hT₀ t
  have hI := hR.2
  have hcard : ∀ T : Finset (Fin m), ((T ∩ G.enteringArcs S).card : ℝ) =
      ∑ e ∈ G.enteringArcs S, incidence T e := by
    intro T
    simp only [incidence]
    rw [Finset.sum_boole]
    congr 2
    ext e; simp [and_comm]
  have h1 : ∑ T, (μ T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
      (1 - (1 - α) ^ t) * ∑ e ∈ G.enteringArcs S, q e +
        (1 - α) ^ t * ((T₀ ∩ G.enteringArcs S).card : ℝ) := by
    calc ∑ T, (μ T).toReal * ((T ∩ G.enteringArcs S).card : ℝ)
        = ∑ e ∈ G.enteringArcs S, ∑ T, (μ T).toReal * incidence T e := by
          simp_rw [hcard, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ e ∈ G.enteringArcs S, ((1 - (1 - α) ^ t) * q e + (1 - α) ^ t * incidence T₀ e) :=
          Finset.sum_le_sum (fun e _ => hI e)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hcard]
  have hp0 : 0 ≤ (1 - α) ^ t := pow_nonneg (by linarith) t
  have hp1 : (1 - α) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hqs : 0 ≤ ∑ e ∈ G.enteringArcs S, q e := Finset.sum_nonneg (fun e _ => hq e)
  have hc := (tree_card G r T₀ hT₀).2 S
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      obtain ⟨A, hA, -, -⟩ := hT₀
      exact (Fin.elim0 A.root)
    · exact h
  have hc' : ((T₀ ∩ G.enteringArcs S).card : ℝ) ≤ (n : ℝ) - 1 := by
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    rw [← this]; exact_mod_cast hc
  have h2 : ∑ T, (μ T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
      ∑ e ∈ G.enteringArcs S, q e + (1 - α) ^ t * ((n : ℝ) - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hc' hp0, mul_nonneg hp0 hqs]
  refine ⟨h2, fun hS => ?_⟩
  have h3 := one_respect_of_expected_crossings G r μ hR.1 S hS
  linarith
