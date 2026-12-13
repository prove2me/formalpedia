-- Prove2me | solution 1 for Kyprianou.Ch02.cadlagTruncatedJumpLeTimeAtomV1
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:12:49.956587+00:00
-- url     : https://prove2.me/submissions/04f75605-8d42-4c19-84e7-836887efe27e

import Mathlib
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution
    (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (m : Measure ℝ≥0)
    (T : ℝ≥0) (C : ℝ) (hm : m (Set.Ioc 0 T) < ⊤)
    (hinc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ENNReal.ofReal (min (1 : ℝ) |f t - f s|) ≤
        m (Set.Ioc s t) + ENNReal.ofReal (C * ((t : ℝ) - (s : ℝ)))) :
    ∀ u : Set.Ioc (0 : ℝ≥0) T,
      ENNReal.ofReal (min (1 : ℝ) |f u - Function.leftLim f u|) ≤ m {u.val} := by
  rintro ⟨u, hu0, huT⟩
  obtain ⟨s, hsmono, hsmem, hslim⟩ := exists_seq_strictMono_tendsto' hu0
  obtain ⟨-, l, hl⟩ := hf u
  have hs' : Tendsto s atTop (𝓝[<] u) :=
    tendsto_nhdsWithin_iff.mpr ⟨hslim, Eventually.of_forall fun n => (hsmem n).2⟩
  have : (𝓝[<] u).NeBot := hs'.neBot
  have hll : Function.leftLim f u = l := leftLim_eq_of_tendsto hl
  have hfs : Tendsto (fun n => f (s n)) atTop (𝓝 l) := hl.comp hs'
  have hL : Tendsto (fun n => ENNReal.ofReal (min (1 : ℝ) |f u - f (s n)|)) atTop
      (𝓝 (ENNReal.ofReal (min (1 : ℝ) |f u - l|))) := by
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    exact (tendsto_const_nhds.min ((tendsto_const_nhds.sub hfs).abs))
  have hI : (⋂ n, Ioc (s n) u) = {u} := by
    ext x
    simp only [mem_iInter, mem_Ioc, mem_singleton_iff]
    constructor
    · intro h
      exact le_antisymm (h 0).2 (le_of_tendsto' hslim fun n => (h n).1.le)
    · rintro rfl n
      exact ⟨(hsmem n).2, le_rfl⟩
  have hM : Tendsto (fun n => m (Ioc (s n) u)) atTop (𝓝 (m {u})) := by
    rw [← hI]
    apply tendsto_measure_iInter_atTop (fun n => measurableSet_Ioc.nullMeasurableSet)
    · intro a b hab
      exact Ioc_subset_Ioc_left (hsmono.monotone hab)
    · refine ⟨0, ne_of_lt (lt_of_le_of_lt (measure_mono ?_) hm)⟩
      exact Ioc_subset_Ioc bot_le huT
  have hR : Tendsto (fun n => m (Ioc (s n) u) + ENNReal.ofReal (C * ((u : ℝ) - (s n : ℝ)))) atTop
      (𝓝 (m {u} + ENNReal.ofReal (C * ((u : ℝ) - (u : ℝ))))) := by
    apply hM.add
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub ((NNReal.continuous_coe.tendsto _).comp hslim))
  have := le_of_tendsto_of_tendsto' hL hR (fun n => hinc (s n) u (hsmem n).2.le huT)
  simpa [hll] using this
