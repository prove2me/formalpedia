-- Prove2me | solution 1 for RecGaussColoring.Main.theorem_1_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:09:01.168164+00:00
-- url     : https://prove2.me/submissions/d3887ec2-0dca-4e2e-a4ea-8ebfb706820b

import Theorems.hex_29.hex_81.Thm_RecGaussColoring_Main_T15_alg_correct
import Theorems.hex_3a.hex_84.Thm_RecGaussColoring_Main_T15_alg_ram

open RecGaussColoring.Main RecGaussColoring.Main.T15
open Classical

theorem T15glue_sparseExponent_mono {c c' : ℝ} (hc : 0 < c) (h : c ≤ c') :
    sparseExponent c ≤ sparseExponent c' := by
  unfold sparseExponent
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem T15glue_independentExponent_mono {c c' : ℝ} (hc : 0 < c) (h : c ≤ c') :
    independentExponent c ≤ independentExponent c' := by
  unfold independentExponent
  have : 1 / (5 + 3 * c') ≤ 1 / (5 + 3 * c) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

theorem solution (c : ℝ) (hc : 0 < c) (hcD : c < cDagger) :
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
    CongruencyTU.RandSolves encGraph graphSize (SparseDomain (sparseExponent c) n₀)
      graphSize (fun _ => True) (GoodIndependent C (independentExponent c)) := by
  obtain ⟨c', hcc', hc'D⟩ := exists_rat_btwn hcD
  have hc'0 : (0 : ℝ) < c' := hc.trans hcc'
  have hc'0q : (0 : ℚ) < c' := by exact_mod_cast hc'0
  obtain ⟨n₀, hcorr⟩ := alg_correct c' hc'0q hc'D
  obtain ⟨P, p, q, hram⟩ := alg_ram c'
  refine ⟨1 / 16, by norm_num, max n₀ 1, P, p, q, ?_⟩
  intro I hI
  dsimp only [graphSize]
  obtain ⟨h3, hdeg, hn⟩ := hI
  have hn1 : 1 ≤ I.n := le_trans (le_max_right _ _) hn
  have hn0 : n₀ ≤ I.n := le_trans (le_max_left _ _) hn
  have hnR : (1 : ℝ) ≤ I.n := by exact_mod_cast hn1
  have hsp := T15glue_sparseExponent_mono hc hcc'.le
  have hie := T15glue_independentExponent_mono hc hcc'.le
  have hdom' : SparseDomain (sparseExponent c') n₀ I :=
    ⟨h3, hdeg.trans (Real.rpow_le_rpow_of_exponent_le hnR hsp), hn0⟩
  obtain ⟨hbud, hrun⟩ := hram I
  refine ⟨fun s => (hrun s).1, fun h => absurd trivial h, fun _ => ?_⟩
  have key := hcorr I hdom' (p.eval I.n) hbud
  refine le_trans key ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun s hs => by
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hs2 := hs.2
    show GoodIndependent (1 / 16) (independentExponent c) I
      (CongruencyTU.outputAfter P CongruencyTU.noOracle (CongruencyTU.extendCoins s)
        (encGraph I) (p.eval I.n))
    rw [(hrun s).2]
    obtain ⟨S, hdec, hind, hcard⟩ := hs2
    refine ⟨S, hdec, hind, le_trans ?_ hcard⟩
    have := Real.rpow_le_rpow_of_exponent_le hnR hie
    nlinarith)
