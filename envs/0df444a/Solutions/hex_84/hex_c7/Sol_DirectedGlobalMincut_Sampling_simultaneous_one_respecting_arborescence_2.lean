-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.simultaneous_one_respecting_arborescence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:27:49.888304+00:00
-- url     : https://prove2.me/submissions/1dd446f9-f744-46c2-bec5-385cff5fab4a

import Mathlib
import Theorems.hex_a9.hex_f0.Thm_DirectedGlobalMincut_Sampling_one_respect_all_minimal_cuts
import Theorems.hex_e0.hex_60.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point_real
import Theorems.hex_b8.hex_b2.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_kernel
import Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, w e = lam) :
    ∃ T, IsTree G r T ∧ ∀ S, IsRootedMinimum G w r S →
      (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) → OneRespects G T S := by
  obtain ⟨x, hx, hxq⟩ := edmonds_dominated_point_real G r w hw lam hlam hcut
  have hdom : Dominates G r (fun e => w e / lam) :=
    ⟨fun e => div_nonneg (hw e) hlam.le, x, hx, hxq⟩
  obtain ⟨κ, hκT, hκE⟩ := marginal_contraction_kernel G r _ hdom
  -- an arborescence exists since A_r is nonempty
  have hne : ({x | ∃ T, IsTree G r T ∧ x = incidence T} : Set (Fin m → ℝ)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : x ∈ arborescencePolytope G r := hx
    simp only [arborescencePolytope, h, convexHull_empty] at this
    exact this
  obtain ⟨_, T₀, hT₀, -⟩ := hne
  have hq : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, w e / lam ≤ 1 := by
    intro S hS
    rw [← Finset.sum_div, hmin S hS, div_self hlam.ne']
  set K : ℝ := ((n : ℝ) - 1) * ((n : ℝ) - 2) with hK
  have hK0 : 0 ≤ K := by
    have h1 : 1 ≤ n := Fin.pos r
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have : (n : ℝ) = 1 := by exact_mod_cast (by omega : n = 1)
      rw [hK, this]; norm_num
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [hK]; nlinarith
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (K + 1))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hbound := one_respect_all_minimal_cuts G r w hw _ κ hκT hκE hq T₀ hT₀ t
  have hlt : ((n : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) < 1 := by
    have e : ((n : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) = K * (2 : ℝ)⁻¹ ^ t := by
      rw [hK]; ring
    rw [e]
    have hpos : 0 < K + 1 := by linarith
    have h2 : (2 : ℝ)⁻¹ ^ t * (K + 1) < 1 := by
      rw [lt_div_iff₀ hpos] at ht; linarith
    have h3 : 0 ≤ (2 : ℝ)⁻¹ ^ t := by positivity
    nlinarith
  set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  have hsum : ∑ T, (μ T).toReal = 1 := by
    have h1' : ∑ T, μ T = 1 := by
      rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact PMF.tsum_coe μ
    rw [← ENNReal.toReal_sum (fun T _ => PMF.apply_ne_top μ T), h1', ENNReal.toReal_one]
  by_contra hno
  push Not at hno
  have hall : ∑ T, (μ T).toReal *
      (if ∃ S, IsRootedMinimum G w r S ∧ (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ∧
          ¬ OneRespects G T S then 1 else 0) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun T _ => ?_) hsum
    by_cases h0 : μ T = 0
    · simp [h0]
    · have htree := (iterated_marginal_contraction G r _ κ hκT hκE T₀ hT₀ t).1 T
        ((PMF.mem_support_iff _ _).2 h0)
      obtain ⟨S, h1, h2, h3⟩ := hno T htree
      rw [if_pos ⟨S, h1, h2, h3⟩, mul_one]
  linarith
