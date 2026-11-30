-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respect_all_minimal_cuts_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:27.634041+00:00
-- url     : https://prove2.me/submissions/75bcd5ac-1fdd-4f27-b927-57efe5b65ed1

import Mathlib
import Theorems.hex_4d.hex_d4.Thm_DirectedGlobalMincut_Sampling_one_respect_family_union_bound
import Theorems.hex_93.hex_6d.Thm_DirectedGlobalMincut_Sampling_minimal_rooted_min_cuts_disjoint
import Theorems.hex_f9.hex_09.Thm_DirectedGlobalMincut_Sampling_tree_one_respects_singletons
import Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S, IsRootedMinimum G w r S ∧ (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ∧
          ¬ OneRespects G T S then 1 else 0) ≤
      ((n : ℝ) - 1) / 2 * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by
  set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  set M := Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
      ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) with hM
  set F := M.filter (fun S => 2 ≤ S.card) with hF
  have hFp : ∀ S ∈ F, IsRootedCut r S ∧ ∑ e ∈ G.enteringArcs S, q e ≤ 1 := by
    intro S hS
    have h := (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2
    exact ⟨h.1.1, hq S h.1⟩
  have hb := one_respect_family_union_bound G r q κ hκT hκE T₀ hT₀ t F hFp
  -- cardinality bound
  have hdisj := (minimal_rooted_min_cuts_disjoint G r w hw).1
  have hFc : 2 * F.card ≤ n - 1 := by
    have hpd : (F : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro a ha b hb hab
      exact hdisj a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
    have hcard : (F.biUnion id).card = ∑ S ∈ F, S.card := Finset.card_biUnion hpd
    have hsub : F.biUnion id ⊆ Finset.univ.erase r := by
      intro v hv
      obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.1 hv
      have := (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2.1.1.2
      exact Finset.mem_erase.2 ⟨fun h => this (h ▸ hvS), Finset.mem_univ _⟩
    have h1 : 2 * F.card ≤ ∑ S ∈ F, S.card := by
      calc 2 * F.card = ∑ S ∈ F, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ S ∈ F, S.card := Finset.sum_le_sum fun S hS => (Finset.mem_filter.1 hS).2
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    omega
  -- pointwise comparison on the support
  have hpt : ∀ T, (μ T).toReal *
      (if ∃ S, IsRootedMinimum G w r S ∧ (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ∧
          ¬ OneRespects G T S then 1 else 0) ≤
      (μ T).toReal * (if ∃ S ∈ F, ¬ OneRespects G T S then 1 else 0) := by
    intro T
    by_cases h0 : μ T = 0
    · simp [h0]
    · have htree := (iterated_marginal_contraction G r q κ hκT hκE T₀ hT₀ t).1 T
        ((PMF.mem_support_iff _ _).2 h0)
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      split_ifs with h1 h2 h2
      · exact le_refl _
      · exfalso
        obtain ⟨S, hS, hmin, hno⟩ := h1
        apply h2
        refine ⟨S, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hS, hmin⟩, ?_⟩, hno⟩
        by_contra hlt
        push Not at hlt
        have hpos : 0 < S.card := Finset.card_pos.2 hS.1.1
        have hc1 : S.card = 1 := by omega
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc1
        have hv : v ≠ r := fun h => hS.1.2 (by simp [h])
        exact hno (tree_one_respects_singletons G r T htree v hv).1
      · norm_num
      · exact le_refl _
  refine (Finset.sum_le_sum fun T _ => hpt T).trans (hb.trans ?_)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hF0 : F.card = 0 := by omega
    rw [hF0, Nat.cast_zero, zero_mul]
    have h0 : 1 ≤ n := Fin.pos r
    have : (n : ℝ) = 1 := by exact_mod_cast (by omega : n = 1)
    rw [this]; norm_num
  · apply mul_le_mul_of_nonneg_right
    · have : ((2 * F.card : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hFc
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_two] at this
      linarith
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ t := by positivity
      nlinarith
