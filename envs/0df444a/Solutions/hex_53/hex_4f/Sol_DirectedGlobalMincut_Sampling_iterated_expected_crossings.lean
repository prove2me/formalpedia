-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.iterated_expected_crossings
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:53:11.446294+00:00
-- url     : https://prove2.me/submissions/e502643f-c578-4159-a4cf-b42a8086cef3

import Mathlib
import Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction
import Theorems.hex_0d.hex_e3.Thm_DirectedGlobalMincut_Sampling_tree_card

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n)) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
        (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, q e +
          (2 : ℝ)⁻¹ ^ t * ((T₀ ∩ G.enteringArcs S).card : ℝ) ∧
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
        ∑ e ∈ G.enteringArcs S, q e + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) := by
  set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  have hI := (iterated_marginal_contraction G r q κ hκT hκE T₀ hT₀ t).2.1
  have hcard : ∀ T : Finset (Fin m), ((T ∩ G.enteringArcs S).card : ℝ) =
      ∑ e ∈ G.enteringArcs S, incidence T e := by
    intro T
    simp only [incidence]
    rw [Finset.sum_boole]
    congr 2
    ext e; simp [and_comm]
  have h1 : ∑ T, (μ T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
      (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, q e +
        (2 : ℝ)⁻¹ ^ t * ((T₀ ∩ G.enteringArcs S).card : ℝ) := by
    calc ∑ T, (μ T).toReal * ((T ∩ G.enteringArcs S).card : ℝ)
        = ∑ e ∈ G.enteringArcs S, ∑ T, (μ T).toReal * incidence T e := by
          simp_rw [hcard, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ e ∈ G.enteringArcs S, ((1 - (2 : ℝ)⁻¹ ^ t) * q e + (2 : ℝ)⁻¹ ^ t * incidence T₀ e) :=
          Finset.sum_le_sum (fun e _ => hI e)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hcard]
  refine ⟨h1, ?_⟩
  have hp0 : 0 ≤ (2 : ℝ)⁻¹ ^ t := by positivity
  have hp1 : (2 : ℝ)⁻¹ ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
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
  nlinarith [mul_le_mul_of_nonneg_left hc' hp0, mul_nonneg hp0 hqs]
