-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.profileOriginJet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:59:28.559215+00:00
-- url     : https://prove2.me/submissions/d7de12c3-2cb9-4571-9dbb-36ca9688baeb

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (W : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hgb : 0 < parisianDeriv L p q W b)
    (hD : ∀ y ≥ 0, derivWithin (barrierProfile L p q W b) (Ici 0) y =
      if y ≤ b then parisianDeriv L p q W y/parisianDeriv L p q W b else 1)
    (hf : DifferentiableWithinAt ℝ (barrierProfile L p q W b) (Ici 0) 0) :
    let f := barrierProfile L p q W b
    let g := parisianDeriv L p q W
    HasDerivWithinAt f (g 0/g b) (Ici 0) 0 ∧
    ∀ d : ℝ, HasDerivWithinAt g d (Ici 0) 0 →
      boundarySecond f 0 = if b = 0 then 0 else d/g b := by
  dsimp only
  let f := barrierProfile L p q W b
  let g := parisianDeriv L p q W
  have H (y : ℝ) (hy : 0 ≤ y) : boundaryDeriv f y =
      if y ≤ b then g y/g b else 1 := by
    rcases hy.eq_or_lt with h | h
    · subst y
      rw [boundaryDeriv,if_pos rfl]
      exact hD 0 le_rfl
    · unfold boundaryDeriv
      rw [if_neg h.ne', ← derivWithin_of_mem_nhds (Ici_mem_nhds h)]
      exact hD y hy
  have hfR : HasDerivWithinAt f (g 0/g b) (Ici 0) 0 := by
    have hh := hf.hasDerivWithinAt
    change HasDerivWithinAt f _ (Ici 0) 0 at hh
    rw [hD 0 le_rfl, if_pos hb] at hh
    exact hh
  refine ⟨hfR,?_⟩
  intro d hd
  rw [boundarySecond,if_pos rfl]
  by_cases h : b = 0
  · rw [if_pos h]
    have hK : EqOn (boundaryDeriv f) (fun _ => (1:ℝ)) (Ici 0) := by
      intro y hy
      rcases (mem_Ici.mp hy).eq_or_lt with he | hp
      · have hy' : y = 0 := he.symm
        subst y
        rw [H 0 le_rfl, if_pos hb, h,div_self (by simpa only [g,h] using hgb.ne')]
      · rw [H y hp.le,if_neg (by simpa only [h] using hp.not_ge)]
    rw [derivWithin_congr hK (hK (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl))]
    simp
  · rw [if_neg h]
    have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm h)
    have he : boundaryDeriv f =ᶠ[𝓝[Ici 0] (0:ℝ)] fun y => g y/g b := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb')] with y hy hy'
      rw [H y hy, if_pos (le_of_lt (show y < b from hy'))]
    have Hd := ((hd.div_const (g b)).congr_of_eventuallyEq_of_mem he (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl))
    exact Hd.derivWithin (uniqueDiffWithinAt_Ici _)
