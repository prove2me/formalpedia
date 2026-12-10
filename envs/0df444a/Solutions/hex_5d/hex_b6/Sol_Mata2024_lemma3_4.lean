-- Prove2me | solution 1 for Mata2024.lemma3_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:10:00.131948+00:00
-- url     : https://prove2.me/submissions/258f818e-69ac-4da8-b3ad-4fd9eee5491c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_49.hex_87.Thm_Mata2024_candidate_properties
import Theorems.hex_de.hex_e6.Thm_Mata2024_Bridges_positiveLeftApproximationSequence
import Theorems.hex_28.hex_59.Thm_Mata2024_Bridges_leftSlopeFromLeft
import Theorems.hex_9f.hex_18.Thm_Mata2024_Bridges_clippedPayoffSlopeEndpoints
import Theorems.hex_8b.hex_bd.Thm_Mata2024_Bridges_candidateWeakDrawdownData
import Theorems.hex_45.hex_cb.Thm_Mata2024_Bridges_occupationProductBounded
import Theorems.hex_a6.hex_45.Thm_Mata2024_Bridges_occupationAffineBounded
import Theorems.hex_3f.hex_a3.Thm_Mata2024_Bridges_leftKilledOccupationLimit
import Theorems.hex_46.hex_34.Thm_Mata2024_Bridges_upperPayoffNonnegativeCongr
import Theorems.hex_65.hex_a5.Thm_Mata2024_Bridges_mixedCandidateIVT
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q)
    (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β)
    (hreg : ResolventRegular M) (hb : 0 < candidate M (q+r) r β w) :
    ∃ p ∈ Icc (0 : ℝ) 1, mixedG M (q+r) r β (candidate M (q+r) r β w) p w
      (candidate M (q+r) r β w) = 1 := by
  let α := q+r
  let C := β*α
  let a := candidate M α r β w
  let f (y : ℝ) := β*α-r*mixedSlope w 0 y
  let j (y : ℝ) := β*α-r*mixedSlope w 1 y
  have hα : 0 < α := add_pos hq hr
  have hC : 0 ≤ C := mul_nonneg (by linarith) hα.le
  have ha : 0 < a := hb
  obtain ⟨b,hb0,hba,hbM,hbT⟩ := Mata2024.Bridges.positiveLeftApproximationSequence a ha
  obtain ⟨D,T,hmD,hmS,hmT,hT,hle,hD,hWeak,hStrict⟩ :=
    Mata2024.Bridges.candidateWeakDrawdownData M a ha b hbM hba hbT
  obtain ⟨hmf,hmj,hfC,hjC,hAff,hLeft,hf0⟩ :=
    Mata2024.Bridges.clippedPayoffSlopeEndpoints α r β hr w hw
      (Mata2024.Bridges.leftSlopeFromLeft w (β*α/r) hw.1 hw.2.2.1 hw.2.2.2.1)
  have hOcc (z : ℝ) (V V' : Ω→WithTop ℝ≥0)
      (hmV : Measurable (fun ω => (V' ω : ℝ≥0∞)))
      (hV : ∀ᵐ ω ∂P, (∀ t, upper M z z t ω = z-D t ω) ∧ V ω=V' ω)
      (u : ℝ→ℝ) (B : ℝ) (hB : 0 ≤ B) (hmu : Measurable u) (hu : ∀ y, ‖u y‖ ≤ B) :=
    Mata2024.Bridges.occupationProductBounded P α hα (upper M z z) (fun t ω => z-D t ω)
      V V' u B hB hmu hu (measurable_const.sub hmD) hmV hV
  let W := weakBelow (upper M a a) 0
  let S := strictBelow (upper M a a) 0
  let Sn (z : ℝ) := Noba2021.firstAbove D z
  have hS (z : ℝ) (hz : 0 ≤ z) :
      ∀ᵐ ω ∂P, (∀ t, upper M z z t ω = z-D t ω) ∧
        strictBelow (upper M z z) 0 ω = Sn z ω := hStrict.mono (fun _ h => h z hz)
  have hOccS (z : ℝ) (hz : 0 ≤ z) :=
    (hOcc z (strictBelow (upper M z z) 0) (Sn z) (hmS z) (hS z hz) f C hC hmf hfC).2.2.2
  have hOccW := (hOcc a W T hmT hWeak j C hC hmj hjC).2.2.2
  have hG (z : ℝ) : g M α r β w z =
      β-occupation P α (upper M z z) (strictBelow (upper M z z) 0) f := by
    unfold g
    congr 1
    exact Mata2024.Bridges.upperPayoffNonnegativeCongr M α z z _ _ (fun y hy => (hf0 y hy).symm)
  obtain ⟨_,_,_,hBelow,hAbove,_,_⟩ :=
    Mata2024.candidate_properties P F M hM q r β hq hr hβ w hw
  have h0 : mixedG M α r β a 0 w a ≤ 1 := by
    have H := hAbove a le_rfl
    change g M α r β w a ≤ 1 at H
    rw [hG] at H
    simpa [mixedG,f] using H
  have hLimit := Mata2024.Bridges.leftKilledOccupationLimit P α C a hα hC b hbT hba D T
    (fun n => Sn (b n)) hT hle hD f j hfC hLeft hmD (fun n => hmS (b n)) hmf
  have hLimit' : Tendsto (fun n => g M α r β w (b n)) atTop
      (𝓝 (mixedG M α r β a 1 w a)) := by
    have E (n : ℕ) := hOccS (b n) (hb0 n)
    simp_rw [hG,fun n => E n]
    rw [show mixedG M α r β a 1 w a = β-occupation P α (upper M a a) W j by simp [mixedG,W,j]]
    rw [hOccW]
    exact tendsto_const_nhds.sub hLimit
  have h1 : 1 ≤ mixedG M α r β a 1 w a :=
    ge_of_tendsto hLimit' (Eventually.of_forall (fun n => hBelow (b n) (hb0 n) (hba n)))
  refine Mata2024.Bridges.mixedCandidateIVT M α r β a w hAff ?_ h0 h1
  intro V hV k l
  have hs : ∀ (V' : Ω→WithTop ℝ≥0)
      (hmV : Measurable (fun ω => (V' ω : ℝ≥0∞)))
      (hh : ∀ᵐ ω ∂P, (∀ t, upper M a a t ω = a-D t ω) ∧ V ω=V' ω),
      occupation P α (upper M a a) V (fun y => k*f y+l*j y) =
        k*occupation P α (upper M a a) V f+l*occupation P α (upper M a a) V j := by
    intro V' hmV hh
    exact Mata2024.Bridges.occupationAffineBounded P α hα (upper M a a) (fun t ω => a-D t ω)
      V V' f j C hC hmf hmj hfC hjC (measurable_const.sub hmD) hmV hh k l (hOcc a V V' hmV hh)
  rcases hV with hV|hV
  · subst V
    exact hs (Sn a) (hmS a) (hS a ha.le)
  · subst V
    exact hs T hmT hWeak
