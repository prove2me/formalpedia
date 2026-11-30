-- Prove2me | solution 1 for FoundationsRL.EluderUCB.lemma_10_realized
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:39:36.881603+00:00
-- url     : https://prove2.me/submissions/3ed6a2b4-aa05-49e4-913d-c28a60832e45

import Mathlib
import Definitions.hex_ca.hex_f4.Def_FoundationsRL_EluderUCB_meanReward
import Definitions.hex_6d.hex_1f.Def_FoundationsRL_EluderUCB_IsStructuredBanditProcess
import Definitions.hex_08.hex_f1.Def_FoundationsRL_EluderUCB_IsEmpiricalMinimizer
import Definitions.hex_19.hex_92.Def_FoundationsRL_EluderUCB_confidenceSet
import Theorems.hex_dd.hex_d0.Thm_FoundationsRL_EluderUCB_ville_finite_horizon
import Theorems.hex_3f.hex_66.Thm_FoundationsRL_EluderUCB_reward_hoeffding_step

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open FoundationsRL.EluderUCB

theorem solution {Ω Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Act]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓗 : Filtration ℕ mΩ)
    (M : Kernel Act ℝ) [IsMarkovKernel M] (hM : ∀ p, M p (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (F : Set (Act → ℝ)) (hfin : F.Finite)
    (hF : ∀ f ∈ F, Measurable f ∧ ∀ p, f p ∈ Set.Icc (0 : ℝ) 1)
    (hstar : meanReward M ∈ F) (T : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (π : ℕ → Ω → Act) (r : ℕ → Ω → ℝ) (fhat : ℕ → Ω → Act → ℝ)
    (hproc : IsStructuredBanditProcess P 𝓗 M T π r)
    (hmin : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc 1 T,
      IsEmpiricalMinimizer F (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) :
    P {ω | ¬ ((∀ t ∈ Finset.Icc 1 T,
          meanReward M ∈ confidenceSet F (8 * Real.log (F.ncard / δ))
            (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) ∧
        ∀ τ ∈ Finset.Icc 1 T,
          ∀ f ∈ confidenceSet F (8 * Real.log (F.ncard / δ))
            (fun i => π i ω) (fun i => r i ω) τ (fhat τ ω),
            ∑ t ∈ Finset.Ico 1 τ, (f (π t ω) - meanReward M (π t ω)) ^ 2 ≤
              4 * (8 * Real.log (F.ncard / δ)))} ≤ ENNReal.ofReal δ := by
  by_cases hδ1 : 1 ≤ δ
  · calc _ ≤ (1 : ℝ≥0∞) := prob_le_one
      _ ≤ ENNReal.ofReal δ := by rw [ENNReal.one_le_ofReal]; exact hδ1
  push Not at hδ1
  set fs := meanReward M with hfs_def
  have hfsm : Measurable fs := (hF _ hstar).1
  set n := F.ncard with hn_def
  have hn : 1 ≤ n := by
    have : 0 < F.ncard := (Set.ncard_pos hfin).mpr ⟨_, hstar⟩
    omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log (n / δ) with hL_def
  have hnδ : 1 < (n : ℝ) / δ := by rw [lt_div_iff₀ hδ]; linarith
  have hLpos : 0 < L := Real.log_pos hnδ
  have hexpL : Real.exp (-L) = δ / n := by
    rw [Real.exp_neg, hL_def, Real.exp_log (by linarith)]
    field_simp
  -- the increments
  let Z : (Act → ℝ) → ℕ → Ω → ℝ := fun f t ω =>
    2 * (f (π t ω) - fs (π t ω)) * (r t ω - fs (π t ω)) - (f (π t ω) - fs (π t ω)) ^ 2 / 2
  let E : (Act → ℝ) → Set Ω := fun f =>
    {ω | ∃ τ ∈ Finset.Icc 1 (T + 1), L ≤ ∑ t ∈ Finset.Ico 1 τ, Z f t ω}
  have hE : ∀ f ∈ F, P (E f) ≤ ENNReal.ofReal (δ / n) := by
    intro f hf
    have hfm : Measurable f := (hF f hf).1
    rw [← hexpL]
    refine ville_finite_horizon P 𝓗 T (Z f) ?_ ?_ L
    · intro t ht
      have hπ : Measurable[𝓗 t] (π t) := hproc.measurable_decision t ht
      have hr : Measurable[𝓗 t] (r t) := hproc.measurable_reward t ht
      have h1 : Measurable[𝓗 t] (fun ω => f (π t ω)) := hfm.comp hπ
      have h2 : Measurable[𝓗 t] (fun ω => fs (π t ω)) := hfsm.comp hπ
      exact ((measurable_const.mul (h1.sub h2)).mul (hr.sub h2)).sub
        (((h1.sub h2).pow_const 2).div_const 2)
    · intro t ht G hG
      have hπc : Measurable[preRewardSigma 𝓗 π t] (π t) :=
        (comap_measurable (π t)).mono le_sup_right le_rfl
      have hb : Measurable[preRewardSigma 𝓗 π t] (fun ω => 2 * (f (π t ω) - fs (π t ω))) :=
        measurable_const.mul ((hfm.comp hπc).sub (hfsm.comp hπc))
      have key := reward_hoeffding_step P 𝓗 M hM hfsm T π r hproc t ht G
        (hG.mono le_sup_left le_rfl) _ hb
      refine le_trans (le_of_eq ?_) key
      refine lintegral_congr (fun ω => ?_)
      have e : Z f t ω = 2 * (f (π t ω) - fs (π t ω)) * (r t ω - meanReward M (π t ω)) -
          (2 * (f (π t ω) - fs (π t ω))) ^ 2 / 8 := by
        simp only [Z, hfs_def]; ring
      rw [e]
  -- union bound
  have hU : P (⋃ f ∈ hfin.toFinset, E f) ≤ ENNReal.ofReal δ := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ f ∈ hfin.toFinset, P (E f) ≤ ∑ _f ∈ hfin.toFinset, ENNReal.ofReal (δ / n) :=
          Finset.sum_le_sum (fun f hf => hE f ((Set.Finite.mem_toFinset hfin).mp hf))
      _ = ENNReal.ofReal δ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card F hfin, ← hn_def]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  set N := {ω | ¬ ∀ t ∈ Finset.Icc 1 T,
      IsEmpiricalMinimizer F (fun i => π i ω) (fun i => r i ω) t (fhat t ω)} with hN_def
  have hN : P N = 0 := ae_iff.mp hmin
  -- the deterministic inclusion
  have hsub : {ω | ¬ ((∀ t ∈ Finset.Icc 1 T,
          meanReward M ∈ confidenceSet F (8 * Real.log (F.ncard / δ))
            (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) ∧
        ∀ τ ∈ Finset.Icc 1 T,
          ∀ f ∈ confidenceSet F (8 * Real.log (F.ncard / δ))
            (fun i => π i ω) (fun i => r i ω) τ (fhat τ ω),
            ∑ t ∈ Finset.Ico 1 τ, (f (π t ω) - meanReward M (π t ω)) ^ 2 ≤
              4 * (8 * Real.log (F.ncard / δ)))} ⊆ (⋃ f ∈ hfin.toFinset, E f) ∪ N := by
    intro ω hbad
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨hcE, hcN⟩ := hcon
    have hm : ∀ t ∈ Finset.Icc 1 T,
        IsEmpiricalMinimizer F (fun i => π i ω) (fun i => r i ω) t (fhat t ω) := by
      by_contra h; exact hcN h
    have hZ : ∀ f ∈ F, ∀ τ ∈ Finset.Icc 1 (T + 1), ∑ t ∈ Finset.Ico 1 τ, Z f t ω < L := by
      intro f hf τ hτ
      by_contra h
      push Not at h
      exact hcE f ((Set.Finite.mem_toFinset hfin).mpr hf) ⟨τ, hτ, h⟩
    -- loss identity
    have hA : ∀ (f : Act → ℝ) (τ : ℕ), ∑ i ∈ Finset.Ico 1 τ, (f (π i ω) - r i ω) ^ 2 =
        ∑ i ∈ Finset.Ico 1 τ, (fs (π i ω) - r i ω) ^ 2 +
          ∑ i ∈ Finset.Ico 1 τ, (f (π i ω) - fs (π i ω)) ^ 2 -
          ∑ i ∈ Finset.Ico 1 τ, 2 * (f (π i ω) - fs (π i ω)) * (r i ω - fs (π i ω)) := by
      intro f τ
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hZs : ∀ (f : Act → ℝ) (τ : ℕ), ∑ t ∈ Finset.Ico 1 τ, Z f t ω =
        ∑ i ∈ Finset.Ico 1 τ, 2 * (f (π i ω) - fs (π i ω)) * (r i ω - fs (π i ω)) -
          (∑ i ∈ Finset.Ico 1 τ, (f (π i ω) - fs (π i ω)) ^ 2) / 2 := by
      intro f τ
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    have hD : ∀ (f : Act → ℝ) (τ : ℕ), 0 ≤ ∑ i ∈ Finset.Ico 1 τ, (f (π i ω) - fs (π i ω)) ^ 2 :=
      fun f τ => Finset.sum_nonneg (fun i _ => sq_nonneg _)
    apply hbad
    refine ⟨?_, ?_⟩
    · intro t ht
      have hmt := hm t ht
      simp only [IsEmpiricalMinimizer] at hmt
      have hτ : t ∈ Finset.Icc 1 (T + 1) := by
        simp only [Finset.mem_Icc] at ht ⊢; omega
      have h1 := hZ (fhat t ω) hmt.1 t hτ
      rw [hZs] at h1
      have h2 := hA (fhat t ω) t
      have h3 := hD (fhat t ω) t
      simp only [confidenceSet, Set.mem_setOf_eq]
      refine ⟨hstar, ?_⟩
      rw [← hn_def, ← hL_def]
      linarith
    · intro τ hτ f hf
      have hmt := hm τ hτ
      simp only [IsEmpiricalMinimizer] at hmt
      simp only [confidenceSet, Set.mem_setOf_eq] at hf
      have hτ' : τ ∈ Finset.Icc 1 (T + 1) := by
        simp only [Finset.mem_Icc] at hτ ⊢; omega
      have h1 := hZ f hf.1 τ hτ'
      rw [hZs] at h1
      have h2 := hA f τ
      have h2' := hA (fhat τ ω) τ
      have h4 := hmt.2 fs hstar
      have h5 := hf.2
      rw [← hn_def, ← hL_def] at h5 ⊢
      have h3 := hD (fhat τ ω) τ
      linarith
  calc _ ≤ P ((⋃ f ∈ hfin.toFinset, E f) ∪ N) := measure_mono hsub
    _ ≤ P (⋃ f ∈ hfin.toFinset, E f) + P N := measure_union_le _ _
    _ ≤ ENNReal.ofReal δ := by rw [hN, add_zero]; exact hU
