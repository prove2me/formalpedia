-- Prove2me | solution 1 for Mata2024.Bridges.constantBandStieltjesInitialClip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:41:49.724245+00:00
-- url     : https://prove2.me/submissions/20a56657-02e0-4a96-9b3f-4174ee74c765

import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (a : ℝ) (L R : StieltjesFunction ℝ)
    (hLn : ∀ t < 0, L t = 0) (hRn : ∀ t < 0, R t = 0)
    (hBand : Y 0-L 0+R 0 ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hSing : L.measure ⟂ₘ R.measure) :
    L 0 = max 0 (Y 0-a) ∧ R 0 = max 0 (-Y 0) := by
  have hlN : 0 ≤ L 0 := by
    have H := L.mono (show (-1:ℝ) ≤ 0 by norm_num)
    rw [hLn _ (by norm_num)] at H
    exact H
  have hrN : 0 ≤ R 0 := by
    have H := R.mono (show (-1:ℝ) ≤ 0 by norm_num)
    rw [hRn _ (by norm_num)] at H
    exact H
  have hAtom (A : StieltjesFunction ℝ) (hA : ∀ t < 0, A t = 0) :
      A.measure {0} = ENNReal.ofReal (A 0) := by
    have H : leftLim A 0 = 0 := by
      apply leftLim_eq_of_tendsto
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ u in 𝓝[<] (0:ℝ), u ∈ Iio (0:ℝ))] with s hs
      exact (hA s hs).symm
    rw [A.measure_singleton,H,sub_zero]
  have hL₀ := hAtom L hLn
  have hR₀ := hAtom R hRn
  have hLzero : Y 0-L 0+R 0 < a → L 0 = 0 := by
    intro hn
    have hh := measure_mono_null (s := ({0} : Set ℝ)) (t := {t | Y t-L t+R t < a})
      (singleton_subset_iff.mpr hn) hL
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hL₀ ▸ hh)) hlN
  have hRzero : 0 < Y 0-L 0+R 0 → R 0 = 0 := by
    intro hn
    have hh := measure_mono_null (s := ({0} : Set ℝ)) (t := {t | 0 < Y t-L t+R t})
      (singleton_subset_iff.mpr hn) hR
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hR₀ ▸ hh)) hrN
  have hs : L 0 = 0 ∨ R 0 = 0 := by
    obtain ⟨s,_,hl,hr⟩ := hSing
    by_cases hz : (0:ℝ) ∈ s
    · have hzero := measure_mono_null (singleton_subset_iff.mpr hz) hl
      exact Or.inl (le_antisymm (ENNReal.ofReal_eq_zero.mp (hL₀ ▸ hzero)) hlN)
    · have hzero := measure_mono_null (singleton_subset_iff.mpr (show (0:ℝ) ∈ sᶜ from hz)) hr
      exact Or.inr (le_antisymm (ENNReal.ofReal_eq_zero.mp (hR₀ ▸ hzero)) hrN)
  have hlo := hBand.1
  have hhi := hBand.2
  by_cases hl : L 0 = 0
  · have hh : Y 0 ≤ a := by linarith
    have h₀ : R 0 = max 0 (-Y 0) := by
      by_cases hr : R 0 = 0
      · rw [hr,max_eq_left]; linarith
      · have hb' : Y 0-L 0+R 0 = 0 := le_antisymm (le_of_not_gt (mt hRzero hr)) hlo
        rw [max_eq_right (by linarith)]
        linarith
    exact ⟨hl.trans (max_eq_left (sub_nonpos.mpr hh)).symm,h₀⟩
  · have hr := hs.resolve_left hl
    have hE : Y 0-L 0+R 0 = a := le_antisymm hhi (le_of_not_gt (mt hLzero hl))
    have hx : 0 ≤ Y 0 := by linarith
    rw [hr,max_eq_left (neg_nonpos.mpr hx),max_eq_right (by linarith)]
    exact ⟨by linarith,rfl⟩
