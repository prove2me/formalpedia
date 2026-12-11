-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierInitialUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:48:07.703802+00:00
-- url     : https://prove2.me/submissions/5ff4cfdf-80c1-405e-ad93-97f3f5852609

import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Theorems.hex_3a.hex_40.Thm_Noba2021_Bridges_initialRegulatorAtom
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (b : E → ℝ) (hb : Barriers S b)
    (y : ℝ) (hy : b i ≤ y) (π : Policy Ω) (hπ : IsSwitchBarrier S i b y π) :
    ∀ᵐ ω ∂S.Pmap i, switchReserve S y π 0 ω = b i ∧ π.R 0 ω = 0 := by
  classical
  filter_upwards [Mata2024.Bridges.switchEpochBracket S hS i,hπ.1.2.2,hπ.2]
    with ω hEpoch hPol hBand
  obtain ⟨_,_,hH,hX,_⟩ := hEpoch
  have hb₀ : 0 ≤ b i := by
    rcases hb i with h | ⟨h,_⟩
    · exact h.le
    · simp [h]
  let L (t : ℝ≥0) := π.L t ω
  let R (t : ℝ≥0) := π.R t ω
  let U := switchReserve S y π 0 ω
  have hU : U = y-L 0+R 0 := by simp [U,switchReserve,hX,L,R]
  have hUB : U ∈ Icc 0 (b i) := by simpa only [U,hH] using hBand.1 0
  have hLA : pathMeasure L {0} = ENNReal.ofReal (L 0) :=
    Noba2021.Bridges.initialRegulatorAtom L hPol.1 hPol.2.2.1 hPol.2.2.2.2.1
  have hRA : pathMeasure R {0} = ENNReal.ofReal (R 0) :=
    Noba2021.Bridges.initialRegulatorAtom R hPol.2.1 hPol.2.2.2.1 hPol.2.2.2.2.2
  have hLContact (h : 0 < L 0) : U = b i := by
    by_contra hn
    have H : pathMeasure L ({0}:Set ℝ) ≤
        pathMeasure L {t : ℝ | 0 ≤ t ∧ switchReserve S y π t.toNNReal ω = b (S.H t.toNNReal ω)}ᶜ := by
      apply measure_mono
      intro t ht
      rw [mem_singleton_iff.mp ht]
      simp only [mem_compl_iff,mem_setOf_eq,le_rfl,Real.toNNReal_zero,true_and,hH]
      exact hn
    rw [hLA] at H
    exact (ENNReal.ofReal_pos.mpr h).not_ge (H.trans_eq hBand.2.1)
  have hRContact (h : 0 < R 0) : U = 0 := by
    by_contra hn
    have H : pathMeasure R ({0}:Set ℝ) ≤
        pathMeasure R {t : ℝ | 0 ≤ t ∧ switchReserve S y π t.toNNReal ω = 0}ᶜ := by
      apply measure_mono
      intro t ht
      rw [mem_singleton_iff.mp ht]
      simp only [mem_compl_iff,mem_setOf_eq,le_rfl,Real.toNNReal_zero,true_and]
      exact hn
    rw [hRA] at H
    exact (ENNReal.ofReal_pos.mpr h).not_ge (H.trans_eq hBand.2.2.1)
  have hNo (hl : 0 < L 0) (hr : 0 < R 0) : False := by
    obtain ⟨s,_,hLs,hRs⟩ := hBand.2.2.2
    by_cases h : (0:ℝ) ∈ s
    · have h' := measure_mono_null (singleton_subset_iff.mpr h) hLs
      change pathMeasure L {0} = 0 at h'
      rw [hLA] at h'
      exact (ENNReal.ofReal_pos.mpr hl).ne' h'
    · have h' : (0:ℝ) ∈ sᶜ := h
      have hh := measure_mono_null (singleton_subset_iff.mpr h') hRs
      change pathMeasure R {0} = 0 at hh
      rw [hRA] at hh
      exact (ENNReal.ofReal_pos.mpr hr).ne' hh
  have hR0 : R 0 = 0 := by
    by_contra h
    have hr : 0 < R 0 := lt_of_le_of_ne hPol.2.2.2.1 (Ne.symm h)
    have hl : L 0 = 0 := le_antisymm (le_of_not_gt (fun hl => hNo hl hr)) hPol.2.2.1
    have ht := hRContact hr
    rw [hl,ht] at hU
    linarith
  refine ⟨?_,hR0⟩
  rcases hPol.2.2.1.eq_or_lt with hl | hl
  · change 0 = L 0 at hl
    rw [← hl,hR0] at hU
    exact le_antisymm hUB.2 (by linarith)
  · exact hLContact hl
