-- Prove2me | solution 1 for Kyprianou.Ch06.continuousAdmissibleClocksIndistinguishablyProportional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:32:06.976282+00:00
-- url     : https://prove2.me/submissions/de52ca26-f7b4-4d4c-a4fe-919be28a1387

import Theorems.hex_39.hex_50.Thm_Kyprianou_Ch06_continuousAdmissibleClockProportionalityAtHorizon
import Theorems.hex_e5.hex_19.Thm_Kyprianou_Ch06_continuousClockNaturalFiltrationAndPathFunctional
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_15.hex_83.Thm_Kyprianou_Ch06_continuousClockFiniteHorizonGeometricTail
import Theorems.hex_15.hex_cd.Thm_Kyprianou_Ch06_integrableOfGeometricGridTail
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Continuous admissible maximum clocks are indistinguishably proportional
on a complete probability space. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L L' : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hL' : IsAdmissibleLocalTimeAtMaximum P F X L')
    (hc : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hc' : ∀ᵐ w ∂P, Continuous (fun t => L' t w) ∧ L' 0 w = 0) :
    ∃ c : NNReal, 0 < c ∧ ∀ᵐ w ∂P, ∀ t, L' t w = c * L t w := by
  classical
  obtain ⟨G,hG,hGR,hComplete,hAdapt,hLA,hFun⟩ :=
    continuousClockNaturalFiltrationAndPathFunctional P F X L hX hL hc
  have hGF : IsFiltration (fun t => G t) := ⟨fun _ _ h => G.mono h,G.le⟩
  have hC (a : NNReal) : IsStopTime (fun t => G t) (fun w =>
      sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})) :=
    (WorkerC.delayedContactStopNatural P G X hX hG ⟨hGF,hGR⟩ hComplete hAdapt a).1
  obtain ⟨r0,h0⟩ := hL.2.2.2.2.1
  have hpos : 0 < P {w | 0 < (L r0 w:ℝ)} := by
    have he : {w | 0 < (L r0 w:ℝ)} = {w | L r0 w ≠ 0} := by
      ext w
      change 0 < (L r0 w:ℝ) ↔ L r0 w ≠ 0
      rw [NNReal.coe_pos, pos_iff_ne_zero]
    rw [he]
    exact h0
  obtain ⟨a,ha,rho,hrho,htail⟩ := continuousClockFiniteHorizonGeometricTail
    P F X L hX hL hc r0
  have hInt : Integrable (fun w => (L r0 w:ℝ)) P :=
    integrableOfGeometricGridTail P (L r0)
      ((hL.2.2.1 r0).mono (hL.1.2 r0) le_rfl) a ha rho hrho htail
  have hmean : 0 < ∫ w, (L r0 w:ℝ) ∂P := by
    apply (integral_pos_iff_support_of_nonneg (fun w => NNReal.coe_nonneg (L r0 w)) hInt).2
    rw [show Function.support (fun w => (L r0 w:ℝ)) = {w | L r0 w ≠ 0} from by
      ext w
      simp [Function.support]]
    exact h0
  let c : ℝ := (∫ w, (L' r0 w:ℝ) ∂P)/(∫ w, (L r0 w:ℝ) ∂P)
  have hp (r : NNReal) : 0 ≤ c ∧ ∀ᵐ w ∂P, (L' r w:ℝ) = c*(L r w:ℝ) :=
    continuousAdmissibleClockProportionalityAtHorizon P F (fun t => G t)
      X L L' hX hL hL' hc hc' hGF hGR hC r0 r hpos hmean
  have hcn : 0 ≤ c := (hp r0).1
  have hcp : 0 < c := by
    by_contra! hn
    have hz : c = 0 := le_antisymm hn hcn
    obtain ⟨r1,h1⟩ := hL'.2.2.2.2.1
    have hzero : ∀ᵐ w ∂P, L' r1 w = 0 := by
      filter_upwards [(hp r1).2] with w hw
      rw [hz,zero_mul] at hw
      exact_mod_cast hw
    exact (ne_of_gt h1) (ae_iff.mp hzero)
  have hRat : ∀ᵐ w ∂P, ∀ q : ℚ, (L' (q:ℝ).toNNReal w:ℝ) = c*(L (q:ℝ).toNNReal w:ℝ) :=
    ae_all_iff.mpr (fun q => (hp (q:ℝ).toNNReal).2)
  refine ⟨c.toNNReal,Real.toNNReal_pos.mpr hcp,?_⟩
  filter_upwards [hRat,hc,hc'] with w hq hw hw'
  have he : (fun t : ℝ => (L' t.toNNReal w:ℝ)) =
      (fun t : ℝ => c*(L t.toNNReal w:ℝ)) := by
    apply Rat.denseRange_cast.equalizer
    · exact NNReal.continuous_coe.comp (hw'.1.comp continuous_real_toNNReal)
    · exact continuous_const.mul (NNReal.continuous_coe.comp (hw.1.comp continuous_real_toNNReal))
    · funext q
      exact hq q
  intro t
  have ht := congrFun he (t:ℝ)
  rw [Real.toNNReal_coe] at ht
  apply NNReal.coe_injective
  rw [NNReal.coe_mul,Real.coe_toNNReal _ hcn]
  exact ht
