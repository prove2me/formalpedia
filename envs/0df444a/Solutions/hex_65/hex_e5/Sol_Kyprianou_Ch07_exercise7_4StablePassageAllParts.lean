-- Prove2me | solution 1 for Kyprianou.Ch07.exercise7_4StablePassageAllParts
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:47:04.390255+00:00
-- url     : https://prove2.me/submissions/ea73723c-7b36-467e-911a-d9461c5cc091
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Theorems.hex_8c.hex_93.Thm_ex74_part_i_noCreep
import Theorems.hex_f4.hex_5e.Thm_ex74_part_ii_noCreepNeg
import Theorems.hex_d0.hex_2a.Thm_ex74_part_iii_ladderPotential
import Theorems.hex_3b.hex_63.Thm_ex74_part_iv_tripleLaw
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup : NNReal → Omega → NNReal)
    (Pi U : Measure Real)
    (b : Real) (sigma2 : NNReal)
    (alpha rho : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha ∧ alpha < 2)
    (hRho : 0 < rho ∧ rho < 1)
    (hNoSubordinator : (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => X t omega)) ∧
      (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => -X t omega)))
    (hPositiveJumps : 0 < Pi (Set.Ioi 0))
    (hStableScaling : ∀ t : NNReal, 0 < t ->
       ∀ B : Set Real, MeasurableSet B ->
         P {omega | X t omega ∈ B} =
           P {omega | ((t : Real) ^ (1 / alpha)) * X 1 omega ∈ B})
    (hPositivity : ∀ t : NNReal, 0 < t ->
       P {omega | 0 ≤ X t omega} = ENNReal.ofReal rho)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hAscendingPotential : ∀ B : Set Real, MeasurableSet B ->
       U B = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Lup (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega ∈ B}
         ∂volume) :
    ((∀ x : Real, 0 < x ->
        Kyprianou.Ch05.creepingProbability
           P X (fun _ => (⊤ : WithTop NNReal)) x = 0) ∧
     (Pi (Set.Iio 0) ≠ 0 ->
       ∀ x : Real, 0 < x ->
         Kyprianou.Ch05.creepingProbability
           P (fun t omega => -X t omega)
           (fun _ => (⊤ : WithTop NNReal)) x = 0) ∧
     (∃ cPotential : Real, 0 < cPotential ∧
       ∀ B : Set Real, MeasurableSet B ->
         U B = ∫⁻ h : Real in (B ∩ Set.Ioi 0),
           ENNReal.ofReal
             (cPotential * (h ^ (alpha * rho - 1)) /
               Real.Gamma (alpha * rho)) ∂volume) ∧
     (∃ c : Real,
       0 < c ∧
       c = (Real.sin (Real.pi * alpha * rho) / Real.pi) *
         (Real.Gamma (alpha + 1) /
           (Real.Gamma (alpha * rho) *
            Real.Gamma (alpha * (1 - rho)))) ∧
       ∀ x : Real, 0 < x ->
       ∀ (Au Av Ay : Set Real),
         MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay ->
       P {omega | let lifetime : Omega → WithTop NNReal := fun _ => ⊤
         let tau := Kyprianou.Ch05.passageFiniteTime X lifetime x omega
         Kyprianou.Ch05.PassageFinite X lifetime x omega ∧
         (X tau omega - x) ∈ Au ∧
         (x - Xleft tau omega) ∈ Av ∧
         (x - maximumBeforeUpcrossing X x omega) ∈ Ay} =
       ENNReal.ofReal c *
         ∫⁻ y : Real in (Ay ∩ Set.Icc 0 x),
           (∫⁻ v : Real in (Av ∩ Set.Ici y),
             (∫⁻ u : Real in (Au ∩ Set.Ioi 0),
               ENNReal.ofReal
                 ((x - y) ^ (alpha * rho - 1) *
                  (v - y) ^ (alpha * (1 - rho) - 1) /
                  ((v + u) ^ (1 + alpha))) ∂volume)
            ∂volume) ∂volume)) := by
  exact ⟨ex74_part_i_noCreep P X Xleft F Lup Pi U b sigma2 alpha rho hX hTriplet hLeft hAlpha hRho hNoSubordinator hPositiveJumps hStableScaling hPositivity hLocalUp hAscendingPotential,
    ex74_part_ii_noCreepNeg P X Xleft F Lup Pi U b sigma2 alpha rho hX hTriplet hLeft hAlpha hRho hNoSubordinator hPositiveJumps hStableScaling hPositivity hLocalUp hAscendingPotential,
    ex74_part_iii_ladderPotential P X Xleft F Lup Pi U b sigma2 alpha rho hX hTriplet hLeft hAlpha hRho hNoSubordinator hPositiveJumps hStableScaling hPositivity hLocalUp hAscendingPotential,
    ex74_part_iv_tripleLaw P X Xleft F Lup Pi U b sigma2 alpha rho hX hTriplet hLeft hAlpha hRho hNoSubordinator hPositiveJumps hStableScaling hPositivity hLocalUp hAscendingPotential⟩
