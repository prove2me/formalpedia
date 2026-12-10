-- Prove2me | solution 1 for Mata2024.Bridges.drawdownCandidateContinuousFromOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:52:36.218242+00:00
-- url     : https://prove2.me/submissions/fd0ffb6e-6220-410d-ac18-f78b3039cb61

import Theorems.hex_01.hex_21.Thm_Mata2024_Bridges_drawdownCountableAvoidance
import Theorems.hex_13.hex_d4.Thm_Mata2024_Bridges_drawdownPotentialContinuousGivenAtomless
import Theorems.hex_db.hex_ca.Thm_Mata2024_Bridges_drawdownPotentialRightContinuous
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Theorems.hex_06.hex_09.Thm_Mata2024_Bridges_rightSlopeRightContinuous
import Theorems.hex_46.hex_34.Thm_Mata2024_Bridges_upperPayoffNonnegativeCongr
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (q r β : ℝ)
    (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ→ℝ) (hw : Payoff w (q+r) r β)
    (D : ℝ≥0→Ω→ℝ) (hmD : Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1))
    (hmT : ∀ a, Measurable (fun ω => (Noba2021.firstAbove D a ω : ℝ≥0∞)))
    (hData : ∀ᵐ ω ∂P, ∀ b ≥ 0, (∀ t,upper M b b t ω = b-D t ω) ∧
        strictBelow (upper M b b) 0 ω = Noba2021.firstAbove D b ω)
    (hOcc : downRegular M → ∀ a : ℝ, ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), D t.toNNReal ω ≠ a)
    (hCont : downRegular M → ∀ a, ∀ᵐ ω ∂P, ContinuousAt (fun b => (Noba2021.firstAbove D b ω : ℝ≥0∞)) a) :
    (∀ b ≥ 0, ContinuousWithinAt (g M (q+r) r β w) (Ici b) b) ∧
      (downRegular M → ContinuousOn (g M (q+r) r β w) (Ici 0)) := by
  let α := q+r
  let l := β*α/r
  let f (z : ℝ) := β*α-r*rightSlope w (max 0 z)
  have hα : 0 < α := add_pos hq hr
  obtain ⟨_,hs,hc,_,_,_,_⟩ := Mata2024.Bridges.concaveRightSlopes w l hw.2.2.1 hw.2.2.2.1
  have hfB (x : ℝ) : 0 ≤ f x ∧ f x ≤ β*α := by
    have H := hs (max 0 x) (le_max_left _ _)
    have h := (le_div_iff₀ hr).mp H.2
    dsimp [f,l,α] at *
    constructor <;> nlinarith [H.1]
  have hfM : Monotone f := by
    intro x y hxy
    have H := max_le_max_left 0 hxy
    rcases H.eq_or_lt with he|hl
    · simp [f,he]
    · have h := (hc _ (le_max_left 0 x) _ hl).1.trans (hc _ (le_max_left 0 x) _ hl).2
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left h hr.le) _
  have hfC (z : ℝ) : ContinuousWithinAt f (Ici z) z := by
    have H := Mata2024.Bridges.rightSlopeRightContinuous w l hw.1 hw.2.2.1 hw.2.2.2.1
      (max 0 z) (le_max_left _ _)
    have hz : ContinuousWithinAt (fun u : ℝ => max 0 u) (Ici z) z :=
      (continuous_const.max continuous_id).continuousWithinAt
    have hmaps : MapsTo (fun u : ℝ => max 0 u) (Ici z) (Ici (max 0 z)) :=
      fun u hu => show max 0 z ≤ max 0 u from max_le_max_left 0 (show z ≤ u from hu)
    exact continuousWithinAt_const.sub (continuousWithinAt_const.mul (H.comp hz hmaps))
  have hg (b : ℝ) (hb : 0 ≤ b) : g M α r β w b = β-Hres M α b f b := by
    unfold g
    congr 1
    apply Mata2024.Bridges.upperPayoffNonnegativeCongr M α b b
    intro z hz
    simp [f,max_eq_right (show (0:ℝ) ≤ z from hz)]
  constructor
  · intro b hb
    have H := Mata2024.Bridges.drawdownPotentialRightContinuous M α (β*α) hα f hfM.measurable hfB hfC b hb
    have H' : ContinuousWithinAt (fun b => β-Hres M α b f b) (Ici b) b := by
      have E : insert b (Ioi b) = Ici b := by ext x; simp [le_iff_eq_or_lt,eq_comm]
      rw [← E,continuousWithinAt_insert_self]
      exact continuousWithinAt_const.sub H
    exact H'.congr (fun z hz => (hg z (hb.trans hz))) (hg b hb)
  · intro hd b hb
    have hp := Mata2024.Bridges.drawdownCountableAvoidance P (volume.restrict (Ici (0:ℝ)))
      (fun p : Ω×ℝ => D p.2.toNNReal p.1) hmD (hOcc hd) f hfM b
    have H := Mata2024.Bridges.drawdownPotentialContinuousGivenAtomless M α (β*α) hα f hfM.measurable
      hfB b hb D hmD hmT hData (hCont hd b) (hp.mono (fun _ hw _ => hw))
    exact (continuousWithinAt_const.sub H).congr (fun z hz => (hg z hz)) (hg b hb)
