-- Prove2me | solution 1 for RefractedLevy2010.Bridges.approxBandClockSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:01:43.639083+00:00
-- url     : https://prove2.me/submissions/1465cfd6-1a01-456a-aedd-304cad2cbc2b

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3f.hex_25.Thm_RefractedLevy2010_Bridges_approxUpperClockSandwich

open Set RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} (U V : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (K : ℝ≥0) (l a ε : ℝ) (h : ∀ t ≤ K, |V t ω-U t ω| ≤ ε) :
    min (min (lower U (l+ε) ω) (upper U (a-ε) ω)) (K : ℝ≥0∞) ≤
        min (min (lower V l ω) (upper V a ω)) (K : ℝ≥0∞) ∧
    min (min (lower V l ω) (upper V a ω)) (K : ℝ≥0∞) ≤
        min (min (lower U (l-ε) ω) (upper U (a+ε) ω)) (K : ℝ≥0∞) := by
  have hUpper := Bridges.approxUpperClockSandwich U V ω K a ε h
  let negP (F : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) := -F t w
  have hN : ∀ t ≤ K, |negP V t ω-negP U t ω| ≤ ε := by
    intro t ht
    change |-V t ω - -U t ω| ≤ ε
    rw [show -V t ω - -U t ω = -(V t ω-U t ω) by ring,abs_neg]
    exact h t ht
  have hLower := Bridges.approxUpperClockSandwich (negP U) (negP V) ω K (-l) ε hN
  have hEq (F : ℝ≥0 → Ω → ℝ) (r : ℝ) : upper (negP F) (-r) ω = lower F r ω := by
    simp only [upper,lower,negP,neg_lt_neg_iff]
  rw [show -l-ε = -(l+ε) by ring,show -l+ε = -(l-ε) by ring,hEq,hEq,hEq] at hLower
  have join (p q r : ℝ≥0∞) : min (min p q) r = min (min p r) (min q r) := by ac_rfl
  simp only [join _ _ (K : ℝ≥0∞)]
  exact ⟨min_le_min hLower.1 hUpper.1,min_le_min hLower.2 hUpper.2⟩
