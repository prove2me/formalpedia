-- Prove2me | solution 1 for Kyprianou.Ch06.stableLadderTimePower
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:37:14.520274+00:00
-- url     : https://prove2.me/submissions/f7592bc5-c41e-48ef-981f-344c1e24366d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_23.hex_c1.Thm_Kyprianou_Ch06_stableLaplaceLawNoPositiveLevyMass
import Theorems.hex_4c.hex_97.Thm_Kyprianou_Ch06_stableStrictUpwardPassageTransform
import Theorems.hex_5b.hex_d0.Thm_Kyprianou_Ch06_unitEntranceDiscountImpliesRegularity
import Theorems.hex_e9.hex_4e.Thm_Kyprianou_Ch06_stableRunningMaximumContinuousClock
import Theorems.hex_4a.hex_36.Thm_Kyprianou_Ch06_WorkerC_continuousMaximumClockUniqueness
import Theorems.hex_27.hex_b8.Thm_Kyprianou_Ch06_scaledMaximumClockInversePassage
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open MeasureTheory Filter Set Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (alpha : Real) (kappa : NNReal → Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha)))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hKappa : ∀ (s q : NNReal),
      (∫ omega,
        let tau := inverseLocalTime L s omega
        if tau = ⊤ then (0 : Real) else
          Real.exp (-((q : Real) * (↑(tau.untopD 0) : Real))) ∂P) =
        Real.exp (-(s : Real) * kappa q)) :
    (∃ c : Real, 0 < c ∧
      ∀ q : NNReal, kappa q = c * ((q : Real) ^ (1 / alpha))) := by
  obtain ⟨b,sigma2,nu,hT⟩ := WorkerA.realLevyTripletExists P X hX
  have ha : 0 < alpha := by linarith [hAlpha.1]
  have hneg := stableLaplaceLawNoPositiveLevyMass P X alpha ha hX hStable b sigma2 nu hT
  have hp := stableStrictUpwardPassageTransform P X alpha ha hX hStable b sigma2 nu hT hneg
  have h0 := hp 1 0 zero_le_one le_rfl
  have hunit : (∫ w, let t := firstEntranceTime X 0 (Ioi (0:ℝ)) w
      if t = ⊤ then (0:ℝ) else Real.exp (-(((t.untopD 0 : NNReal):ℝ))) ∂P) = 1 := by
    simpa using h0
  obtain ⟨hopen,hreg⟩ := unitEntranceDiscountImpliesRegularity P X hX hunit
  let M : NNReal → Omega → NNReal := fun t w => (runningMaximum X t w).toNNReal
  have hCM : IsContinuousLocalTimeAtMaximum P F X M :=
    stableRunningMaximumContinuousClock P F X L alpha hAlpha hX hStable hL
      hComplete hAdapted hIndependentOfPast
  have hLcopy := hL
  obtain ⟨hF,hFR,hLa,hPath,hNonzero,hRegen,hCont,hMarked⟩ := hLcopy
  have hCL : IsContinuousLocalTimeAtMaximum P F X L := by
    refine ⟨hF,hLa,?_,hNonzero,hRegen⟩
    filter_upwards [hPath,hCont hreg] with w hw hc
    exact ⟨hc.1,hw.2.1,hc.2,hw.2.2⟩
  obtain ⟨c,hc,hscale⟩ := WorkerC.continuousMaximumClockUniqueness P F X hX
    ⟨hF,hFR⟩ hComplete hAdapted hIndependentOfPast hreg M L hCM hCL
  have hCad := Bridges.genericCadlag P X hX.2.2.2.2
  have hEq : ∀ᵐ w ∂P, inverseLocalTime L 1 w =
      firstEntranceTime X 0 (Ioi (1/c)) w := by
    filter_upwards [hCad,hX.2.1,hscale] with w hw hzero hsc
    have hb (t : NNReal) : BddAbove ((fun s => X s w) '' Icc 0 t) := by
      simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun s => X s w) hw 1 t
    have hsc' (t : NNReal) : (L t w:ℝ) = c*runningMaximum X t w := by
      have hnn : 0 ≤ runningMaximum X t w := by
        rw [← hzero]
        exact le_csSup (hb t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
      rw [hsc t]
      dsimp [M]
      rw [max_eq_left hnn]
    simpa using scaledMaximumClockInversePassage X L w c hc hzero hb hsc' 1
  refine ⟨1/c,one_div_pos.mpr hc,?_⟩
  intro q
  have he : (∫ w, let t := inverseLocalTime L 1 w
        if t = ⊤ then (0:ℝ) else Real.exp (-((q:ℝ)*(((t.untopD 0 : NNReal):ℝ)))) ∂P) =
      ∫ w, let t := firstEntranceTime X 0 (Ioi (1/c)) w
        if t = ⊤ then (0:ℝ) else Real.exp (-((q:ℝ)*(((t.untopD 0 : NNReal):ℝ)))) ∂P := by
    apply integral_congr_ae
    filter_upwards [hEq] with w hw
    simp only [hw]
  have h := hKappa 1 q
  rw [he] at h
  have hpass := hp (q:ℝ) (1/c) q.coe_nonneg (one_div_pos.mpr hc).le
  simp only [neg_mul] at h hpass
  rw [hpass] at h
  have hh := Real.exp_injective h
  simp at hh
  simpa only [one_div] using hh.symm
