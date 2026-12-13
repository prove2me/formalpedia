-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperPassageAtLevel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:45:37.73672+00:00
-- url     : https://prove2.me/submissions/7e37535b-d2a7-49ec-b93e-cd18ad3b5b0e

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_bc.hex_57.Thm_RefractedLevy2010_Bridges_finiteRuinAtBoundary

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hL : ∀ t > 0, ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l))
    (hJ : ∀ t l, 0 < t → Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l) → U t ω ≤ l)
    (a : ℝ) (ha : U 0 ω ≤ a) (t : ℝ≥0) (ht : upper U a ω = (t : ℝ≥0∞)) :
    U t ω = a := by
  let V (s : ℝ≥0) (ω' : Ω) := a-U s ω'
  have hV : lower V 0 ω = upper U a ω := by simp [V,upper,lower,sub_neg]
  have hGe : a ≤ U t ω := by
    have he := (Bridges.finiteRuinAtBoundary V ω (fun u => continuousWithinAt_const.sub (hR u))
      (sub_nonneg.mpr ha) t (hV.trans ht)).1
    exact sub_nonpos.mp he
  refine le_antisymm ?_ hGe
  by_cases ht0 : t = 0
  · simpa [ht0] using ha
  have htp : 0 < t := pos_iff_ne_zero.mpr ht0
  obtain ⟨l,hl⟩ := hL t htp
  by_contra! h
  have hAl : a < l := h.trans_le (hJ t l htp hl)
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,htp⟩
  have hp : ∀ᶠ s in 𝓝[<] t, 0 < s :=
    nhdsWithin_le_nhds (Ioi_mem_nhds htp)
  obtain ⟨s,hsA,hs0,hst⟩ := ((hl.eventually (Ioi_mem_nhds hAl)).and
    (hp.and self_mem_nhdsWithin)).exists
  have hclock : upper U a ω ≤ (s : ℝ≥0∞) := (iInf_le _ s).trans (iInf_le _ ⟨hs0,hsA⟩)
  rw [ht] at hclock
  exact (mem_Iio.mp hst).not_ge (ENNReal.coe_le_coe.mp hclock)
