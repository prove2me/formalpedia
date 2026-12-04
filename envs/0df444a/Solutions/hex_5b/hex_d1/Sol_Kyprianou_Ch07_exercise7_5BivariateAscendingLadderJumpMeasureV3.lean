-- Prove2me | solution 1 for Kyprianou.Ch07.exercise7_5BivariateAscendingLadderJumpMeasureV3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:00:39.150266+00:00
-- url     : https://prove2.me/submissions/136eccaf-7764-445a-bbab-e42e5773357d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_6f.hex_09.Thm_actualDescendingPotentialReducesToUnitHeightBySurvivalV1
import Theorems.hex_cb.hex_ac.Thm_actualAscendingSmallLocalTimeJumpCountMatchesDescendingPotentialV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (PiAsc Uhat : Measure (NNReal × Real))
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hWienerHopfScale :
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Lup 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) *
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Ldown 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) = 1)
    (hAscJumpMeasure : ∀ B : Set (NNReal × Real),
      MeasurableSet B → (0 : NNReal × Real) ∉ B →
      Tendsto (fun h : Real =>
        ENNReal.ofReal (1 / h) *
          (∫⁻ omega,
            (∑' s : NNReal,
              if 0 < s ∧ s ≤ Real.toNNReal h then
                let tau := Kyprianou.Ch06.inverseLocalTime Lup s omega
                let tauLeft :=
                  Kyprianou.Ch06.inverseLocalTimeLeft Lup s omega
                if tau ≠ ⊤ ∧ tauLeft ≠ ⊤ ∧
                    ((tau.untopD 0 - tauLeft.untopD 0),
                     Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega -
                     sSup {a : Real | ∃ r : NNReal, r < s ∧
                       (Kyprianou.Ch06.inverseLocalTime Lup r omega) ≠ ⊤ ∧
                       a = Kyprianou.Ch06.runningMaximum X
                         ((Kyprianou.Ch06.inverseLocalTime Lup r omega).untopD 0) omega})
                      ∈ B
                then (1 : ENNReal) else 0
              else 0) ∂P))
        (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds (PiAsc B)))
    (hUhat : ∀ B : Set (NNReal × Real), MeasurableSet B →
      Uhat B =
        ∫⁻ s : Real in Set.Ici 0,
          P {omega | let tau :=
            Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal s) omega
            tau ≠ ⊤ ∧
            ((tau.untopD 0),
             Kyprianou.Ch06.runningMaximum
                (fun t omega => -X t omega) (tau.untopD 0) omega) ∈ B}
          ∂volume) :
    ((∀ (At : Set NNReal) (Ah : Set Real),
      MeasurableSet At → MeasurableSet Ah →
      (∀ h : Real, h ∈ Ah → 0 < h) →
      PiAsc {zh | zh.1 ∈ At ∧ zh.2 ∈ Ah} =
        ∫⁻ zt : NNReal × Real in {zt | zt.1 ∈ At ∧ 0 ≤ zt.2},
          Pi {z : Real | z - zt.2 ∈ Ah} ∂Uhat) ∧
     (Pi (Set.Iio 0) = 0 →
       (∀ᵐ omega ∂P, ∀ s : NNReal,
         let tau := Kyprianou.Ch06.inverseLocalTime Ldown s omega
         tau ≠ ⊤ →
           Kyprianou.Ch06.runningMaximum
             (fun t w => -X t w) (tau.untopD 0) omega = (s : Real)) →
       ∀ (At : Set NNReal) (Ah : Set Real),
       MeasurableSet At → MeasurableSet Ah →
       (∀ h : Real, h ∈ Ah → 0 < h) →
       PiAsc {zh | zh.1 ∈ At ∧ zh.2 ∈ Ah} =
         ∫⁻ theta : Real in Set.Ici 0,
           P {omega | let tau :=
             (Kyprianou.Ch06.inverseLocalTime Ldown
               (Real.toNNReal theta) omega)
             tau ≠ ⊤ ∧ (tau.untopD 0) ∈ At} *
           Pi {z : Real | z - theta ∈ Ah} ∂volume)) := by
  have hCount := actualAscendingSmallLocalTimeJumpCountMatchesDescendingPotentialV1 P X F Lup Ldown b
    sigma2 Pi Uhat hX hNonCompound hXTriplet hUp hDown hWienerHopfScale hUhat

  letI : (nhdsWithin (0:ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hFirst (At : Set NNReal) (Ah : Set ℝ) (ht : MeasurableSet At) (hm : MeasurableSet Ah)
      (hp : ∀ h : ℝ, h ∈ Ah → 0 < h) :
      PiAsc {zh | zh.1 ∈ At ∧ zh.2 ∈ Ah} =
        ∫⁻ zt : NNReal × Real in {zt | zt.1 ∈ At ∧ 0 ≤ zt.2},
          Pi {z : Real | z - zt.2 ∈ Ah} ∂Uhat := by
    let B : Set (NNReal × ℝ) := {zh | zh.1 ∈ At ∧ zh.2 ∈ Ah}
    have hB : MeasurableSet B := (ht.preimage measurable_fst).inter (hm.preimage measurable_snd)
    have hB0 : (0 : NNReal × ℝ) ∉ B := by
      intro h
      exact (lt_irrefl (0:ℝ)) (hp _ h.2)
    have hAsc := hAscJumpMeasure {zh : NNReal × ℝ | zh.1 ∈ At ∧ zh.2 ∈ Ah} hB hB0
    refine tendsto_nhds_unique hAsc ?_
    apply (hCount At Ah ht hm hp).congr'
    filter_upwards with h
    congr 1
    apply lintegral_congr
    intro w
    apply tsum_congr
    intro s
    split_ifs <;> simp_all
  refine ⟨hFirst,?_⟩
  intro _ hUnit At Ah ht hm hp
  letI : SigmaFinite Pi := by
    have h0 := hXTriplet.1
    have hFin := hXTriplet.2.1
    let f (z : ℝ) := if z = 0 then (1 : ENNReal) else ENNReal.ofReal (min 1 (z^2))
    have hm : Measurable f := by
      apply Measurable.ite (measurableSet_singleton 0) measurable_const
      fun_prop
    have hn (z : ℝ) : f z ≠ 0 := by
      by_cases hz : z = 0
      · simp [f,hz]
      · change (if z = 0 then (1 : ENNReal) else ENNReal.ofReal (min 1 (z^2))) ≠ 0
        rw [if_neg hz]
        exact ENNReal.ofReal_ne_zero_iff.mpr (lt_min (by norm_num) (sq_pos_of_ne_zero hz))
    have ht (z : ℝ) : f z ≠ ⊤ := by
      by_cases hz : z = 0 <;> simp [f,hz,ENNReal.ofReal_ne_top]
    have hEq : f =ᵐ[Pi] fun z => ENNReal.ofReal (min 1 (z^2)) := by
      have h : ∀ᵐ z ∂Pi, z ≠ 0 := by
        rw [ae_iff]
        simpa using h0
      filter_upwards [h] with z hz
      exact if_neg hz
    letI : IsFiniteMeasure (Pi.withDensity f) := ⟨by
      rw [withDensity_apply f MeasurableSet.univ,Measure.restrict_univ,lintegral_congr_ae hEq]
      exact hFin⟩
    rw [← withDensity_inv_same (μ := Pi) hm (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall ht)]
    exact SigmaFinite.withDensity_of_ne_top' (fun z => ENNReal.inv_ne_top.mpr (hn z))
  rw [hFirst At Ah ht hm hp]
  exact actualDescendingPotentialReducesToUnitHeightBySurvivalV1 P (fun t w => -X t w) F Ldown
    (Kyprianou.Ch07.realLevyProcessNegation P X hX) hDown Pi Uhat hUhat hUnit At Ah ht hm
