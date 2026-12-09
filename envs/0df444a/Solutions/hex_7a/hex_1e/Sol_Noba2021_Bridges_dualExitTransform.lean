-- Prove2me | solution 1 for Noba2021.Bridges.dualExitTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:51:43.40252+00:00
-- url     : https://prove2.me/submissions/2a0a5e93-5fd3-4e25-ab85-2a3a9fed4478

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M N : Model P F)
    (hX : ∀ t ω, N.X t ω = -M.X t ω) (q a x : ℝ) :
    phiUp N q a (a-x) = phiDown M q a x ∧
      phiDown N q a (a-x) = phiUp M q a x := by
  let Y (t : ℝ≥0) (ω : Ω) := a-x+N.X t ω
  let Z (t : ℝ≥0) (ω : Ω) := x+M.X t ω
  have h (t : ℝ≥0) (ω : Ω) : Y t ω = a-Z t ω := by
    simp only [Y,Z,hX]
    ring
  have hu (ω : Ω) : firstAbove Y a ω = firstBelow Z 0 ω := by
    unfold firstAbove firstBelow
    congr 1
    ext t
    constructor
    · rintro ⟨s,hs,hh,rfl⟩
      exact ⟨s,hs,by linarith [h s ω],rfl⟩
    · rintro ⟨s,hs,hh,rfl⟩
      exact ⟨s,hs,by linarith [h s ω],rfl⟩
  have hd (ω : Ω) : firstBelow Y 0 ω = firstAbove Z a ω := by
    unfold firstAbove firstBelow
    congr 1
    ext t
    constructor
    · rintro ⟨s,hs,hh,rfl⟩
      exact ⟨s,hs,by linarith [h s ω],rfl⟩
    · rintro ⟨s,hs,hh,rfl⟩
      exact ⟨s,hs,by linarith [h s ω],rfl⟩
  constructor <;> unfold phiUp phiDown <;> apply integral_congr_ae
  · exact Eventually.of_forall (fun ω => by
      change (if firstAbove Y a ω < firstBelow Y 0 ω then _ else _) = _
      rw [hu,hd])
  · exact Eventually.of_forall (fun ω => by
      change (if firstBelow Y 0 ω < firstAbove Y a ω then _ else _) = _
      rw [hu,hd])
