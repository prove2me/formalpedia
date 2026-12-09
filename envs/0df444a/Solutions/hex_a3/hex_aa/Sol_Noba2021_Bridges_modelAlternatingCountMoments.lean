-- Prove2me | solution 1 for Noba2021.Bridges.modelAlternatingCountMoments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:43:53.949859+00:00
-- url     : https://prove2.me/submissions/18b89f94-a610-451b-9d5f-a37bd966bb94

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_4c.Thm_Noba2021_Bridges_alternatingBarrierDiscountLaws
import Theorems.hex_79.hex_65.Thm_Noba2021_Bridges_clockOrderFromRestartDisplacement
import Theorems.hex_f5.hex_96.Thm_Noba2021_Bridges_discountedBarrierDenominator
import Theorems.hex_8a.hex_a0.Thm_Noba2021_Bridges_renewalBarrierCycleValues
import Theorems.hex_bd.hex_f2.Thm_Noba2021_Bridges_expectedDiscountedRenewalMass
import Theorems.hex_ed.hex_8e.Thm_Noba2021_Bridges_discountedRenewalLocallyFinite
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x : ℝ) (hq : 0 < q) (ha : 0 < a) :
    let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    let D0 := 1-nu M q a*nuX M q 0 a
    ∃ U D : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsStoppingTime F (U n) ∧ IsStoppingTime F (D n)) ∧ U 0 = firstAbove (lower M x) a ∧
      (∀ n, (∀ ω, U n ω = ⊤ → D n ω = ⊤) ∧ (∀ ω, D n ω = ⊤ → U (n+1) ω = ⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω = (s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
          (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω = (s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L)) ∧
      Summable (fun n => ∫ ω, disc q (U n ω) ∂P) ∧
      Summable (fun n => ∫ ω, disc q (D n ω) ∂P) ∧
      (∑' n, ∫ ω, disc q (U n ω) ∂P) = nuX M q x a / D0 ∧
      (∑' n, ∫ ω, disc q (D n ω) ∂P) = nuX M q x a * nu M q a / D0 ∧
      (∀ᵐ ω ∂P, (∀ n, U n ω ≤ D n ω ∧ D n ω ≤ U (n+1) ω) ∧
        ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N,
          (t:WithTop ℝ≥0) < U n ω ∧ (t:WithTop ℝ≥0) < D n ω) := by
  dsimp only
  obtain ⟨U,D,hUD,h0,hStep⟩ :=
    Noba2021.Bridges.alternatingBarrierDiscountLaws M q a x hq ha
  obtain ⟨hν,hν₁,hνx,_⟩ := Noba2021.Bridges.discountedBarrierDenominator M q a hq ha
  let L (n : ℕ) := ∫ ω, disc q (U n ω) ∂P
  let R (n : ℕ) := ∫ ω, disc q (D n ω) ∂P
  have hL0 : L 0 = nuX M q x a := by unfold L nuX; rw [h0]
  have hR (n : ℕ) : R n = nu M q a * L n := (hStep n).2.2.2.2.1
  have hL (n : ℕ) : L (n+1) = nuX M q 0 a * R n := (hStep n).2.2.2.2.2
  obtain ⟨hSL,hSR,hSumL,hSumR⟩ := Noba2021.Bridges.renewalBarrierCycleValues
    (nuX M q x a) (nu M q a) (nuX M q 0 a) (hνx x).1 hν hν₁
    (hνx 0).1 (hνx 0).2 L R hL0 hR hL
  have hM (T : Ω → WithTop ℝ≥0) (hT : IsStoppingTime F T) : Measurable T :=
    hT.measurable.mono hT.measurableSpace_le le_rfl
  have hLim := (Noba2021.Bridges.expectedDiscountedRenewalMass P q hq U
    (fun n => hM _ (hUD n).1) hSL).2
  have hOrd := Noba2021.Bridges.clockOrderFromRestartDisplacement P U D
    (fun n => (hStep n).1) (fun n => (hStep n).2.1)
    (fun n => (hStep n).2.2.1.mono fun ω h s hs => ⟨_,h s hs⟩)
    (fun n => (hStep n).2.2.2.1.mono fun ω h s hs => ⟨_,h s hs⟩)
  refine ⟨U,D,hUD,h0,fun n => ⟨(hStep n).1,(hStep n).2.1,(hStep n).2.2.1,(hStep n).2.2.2.1⟩,
    hSL,hSR,hSumL,hSumR,?_⟩
  filter_upwards [hOrd,hLim] with ω hO hf
  refine ⟨hO.1,fun t => ?_⟩
  obtain ⟨n,hn⟩ := Noba2021.Bridges.discountedRenewalLocallyFinite
    (fun i => U i ω) hO.2.1 q hq.le hf t
  exact ⟨n,fun i hi => ⟨hn i hi,(hn i hi).trans_le (hO.1 i).1⟩⟩
