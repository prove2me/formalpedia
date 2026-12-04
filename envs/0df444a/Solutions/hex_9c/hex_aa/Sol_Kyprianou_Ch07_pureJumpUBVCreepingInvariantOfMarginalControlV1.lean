-- Prove2me | solution 1 for Kyprianou.Ch07.pureJumpUBVCreepingInvariantOfMarginalControlV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T12:47:47.638743+00:00
-- url     : https://prove2.me/submissions/3b22f9c1-e68c-4442-9f46-7f972f31225f

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_4f.hex_8a.Thm_Kyprianou_Ch07_pureJumpUBVFrullaniCreepingSlopeV1
import Theorems.hex_03.hex_b4.Thm_Kyprianou_Ch07_frullaniMarginalControlSlopePositivityV1
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤))
    {Omega' : Type} [MeasurableSpace Omega']
    (Q : Measure Omega') [IsProbabilityMeasure Q]
    (Y : NNReal → Omega' → ℝ) (b' : ℝ) (Pi' : Measure ℝ)
    (hY : Kyprianou.Ch06.IsRealLevyProcess Q Y)
    (hNCY : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess Q Y)
    (hTY : Kyprianou.Ch06.IsLevyKhintchineTriplet Q Y b' 0 Pi')
    (hUVY : ¬ ((∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi') < ⊤))
    (R : NNReal) (hClose : ∀ (q t : ℝ), 0 ≤ q → 0 < t →
        |(∫ w, (if 0 < X t.toNNReal w then 1 - Real.exp (-q * X t.toNNReal w) else 0) ∂P) -
         (∫ w, (if 0 < Y t.toNNReal w then 1 - Real.exp (-q * Y t.toNNReal w) else 0) ∂Q)| ≤ (R : ℝ) * t) :
    (0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1) ↔
    (0 < Kyprianou.Ch05.creepingProbability Q Y (fun _ => (⊤ : WithTop NNReal)) 1) := by
  obtain ⟨d, hd, hIntX, hLimX, hCX⟩ :=
    Kyprianou.Ch07.pureJumpUBVFrullaniCreepingSlopeV1 P X b sigma2 Pi
      hX hNonCompound hTriplet hGaussianZero hUnboundedVariation
  obtain ⟨e, he, hIntY, hLimY, hCY⟩ :=
    Kyprianou.Ch07.pureJumpUBVFrullaniCreepingSlopeV1 Q Y b' 0 Pi'
      hY hNCY hTY rfl hUVY
  exact hCX.trans ((Kyprianou.Ch07.frullaniMarginalControlSlopePositivityV1
      _ _ R d e hd he hIntX hIntY (fun q t hq ht => hClose q t hq.le ht) hLimX hLimY).trans hCY.symm)
