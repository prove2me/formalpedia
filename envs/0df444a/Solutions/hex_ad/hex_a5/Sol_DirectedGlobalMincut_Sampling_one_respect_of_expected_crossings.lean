-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respect_of_expected_crossings
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:24:34.5489+00:00
-- url     : https://prove2.me/submissions/689f1522-e6d5-45d4-ad9c-777962fdd196

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
import Theorems.hex_5b.hex_ca.Thm_DirectedGlobalMincut_Sampling_arborescence_crosses

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace EC

lemma pmf_sum_one {α : Type} [Fintype α] (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  have h := μ.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), h, ENNReal.toReal_one]

end EC

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (μ : PMF (Finset (Fin m)))
    (hμ : ∀ T ∈ μ.support, IsTree G r T) (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    2 - ∑ T, (μ T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
      ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by
  have key : ∀ T, (μ T).toReal * 2 - (μ T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
      (μ T).toReal * (if OneRespects G T S then 1 else 0) := by
    intro T
    by_cases hT : μ T = 0
    · simp [hT]
    have htree : IsTree G r T := hμ T ((PMF.mem_support_iff μ T).mpr hT)
    have h1 := arborescence_crosses G r T htree S hS
    have hnn : 0 ≤ (μ T).toReal := ENNReal.toReal_nonneg
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hnn
    unfold OneRespects
    split_ifs with h
    · rw [h]; norm_num
    · have h2 : 2 ≤ (T ∩ G.enteringArcs S).card := by omega
      have : (2 : ℝ) ≤ ((T ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast h2
      linarith
  have hsum := Finset.sum_le_sum (fun T (_ : T ∈ Finset.univ) => key T)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, EC.pmf_sum_one, one_mul] at hsum
  exact hsum
