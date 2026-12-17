-- Prove2me | solution 1 for PriceQualityService.Dealer.optimal_level_sets
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-08T09:39:25.852361+00:00
-- url     : https://prove2.me/submissions/11d3b74e-b665-40f0-9627-8368ddd959cf

import Mathlib
import Definitions.hex_c7.hex_44.Def_PriceQualityService_Dealer_Model
import Definitions.hex_9a.hex_92.Def_PriceQualityService_Dealer_Breakpoints
import Theorems.hex_c9.hex_51.Thm_PriceQualityService_Dealer_eq_EC_11
import Theorems.hex_05.hex_29.Thm_PriceQualityService_Dealer_hMax_piecewise
import Theorems.hex_b3.hex_52.Thm_PriceQualityService_Dealer_H_fixed_point

open Finset PriceQualityService.Dealer in
theorem solution {N : ℕ} (α a b c s p q : Fin N → ℝ) (ts tl : ℝ) (hts : ts < tl)
    (hs : ∀ i, 0 < s i) (hg : ∀ i, 0 ≤ a i - b i * q i)
    (rstar : ℝ) (hrstar : rstar = bigH α a b c s p q ts tl rstar) :
    Disjoint (univ.filter fun i => rstar ≤ adjustedMarkup a b c s p q ts tl i)
        ((univ.filter fun i => rstar ≤ markup a b c p q ts i) \
          univ.filter fun i => rstar ≤ adjustedMarkup a b c s p q ts tl i) ∧
    dealerProfit α a b c s p q ts tl
        (univ.filter fun i => rstar ≤ adjustedMarkup a b c s p q ts tl i)
        ((univ.filter fun i => rstar ≤ markup a b c p q ts i) \
          univ.filter fun i => rstar ≤ adjustedMarkup a b c s p q ts tl i) = rstar ∧
    ∀ Sl Ss : Finset (Fin N), Disjoint Sl Ss →
      dealerProfit α a b c s p q ts tl Sl Ss ≤
        dealerProfit α a b c s p q ts tl
          (univ.filter fun i => rstar ≤ adjustedMarkup a b c s p q ts tl i)
          ((univ.filter fun i => rstar ≤ markup a b c p q ts i) \
            univ.filter fun i => rstar ≤ adjustedMarkup a b c s p q ts tl i) := by
  classical
  set L : Finset (Fin N) := univ.filter fun i => rstar ≤ adjustedMarkup a b c s p q ts tl i
  set S : Finset (Fin N) := (univ.filter fun i => rstar ≤ markup a b c p q ts i) \ L
  have hd : Disjoint L S := Finset.disjoint_sdiff
  -- pointwise decomposition of `h_i(r*)`
  have hpt : ∀ i, hMax α a b c s p q ts tl i rstar =
      (if i ∈ L then hLong α a b c s p q tl i rstar else 0) +
        (if i ∈ S then hShort α a b c s p q ts i rstar else 0) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hMax_piecewise α a b c s p q ts tl hts i (hs i) (hg i)
    by_cases hx : rstar ≤ adjustedMarkup a b c s p q ts tl i
    · have hL : i ∈ L := by simp [L, hx]
      have hS : i ∉ S := by simp [S, hL]
      rw [if_pos hL, if_neg hS, h1 rstar hx, add_zero]
    · have hL : i ∉ L := by simp [L, hx]
      push_neg at hx
      by_cases hz : rstar ≤ markup a b c p q ts i
      · have hS : i ∈ S := by simp [S, hL, hz]
        rw [if_neg hL, if_pos hS, h2 rstar hx hz, zero_add]
      · have hS : i ∉ S := by simp [S, hz]
        push_neg at hz
        rw [if_neg hL, if_neg hS, h3 rstar hz, add_zero]
  have hsum : rstar = ∑ i ∈ L, hLong α a b c s p q tl i rstar +
      ∑ i ∈ S, hShort α a b c s p q ts i rstar := by
    refine hrstar.trans ?_
    show ∑ i, hMax α a b c s p q ts tl i rstar = _
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib,
      Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter]
  have hprof : dealerProfit α a b c s p q ts tl L S = rstar :=
    ((eq_EC_11 α a b c s p q ts tl L S hd rstar).2 hsum).symm
  refine ⟨hd, hprof, ?_⟩
  intro Sl Ss hd'
  rw [hprof]
  exact ((H_fixed_point α a b c s p q ts tl).2.2.2 rstar hrstar).2 ⟨Sl, Ss, hd', rfl⟩
