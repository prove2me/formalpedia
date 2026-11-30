-- Prove2me | solution 1 for Kyprianou.Ch05.subordinatorFiniteMeanJumpMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:55:30.748809+00:00
-- url     : https://prove2.me/submissions/158c3be4-a705-4830-8269-bb631957f5eb

import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_c3.hex_fe.Thm_Kyprianou_Ch05_killedSubordinatorPositiveLevyMeasureV1
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
import Theorems.hex_56.hex_4a.Thm_Kyprianou_Ch05_canonicalPositiveSubordinatorMarginalsV2
import Theorems.hex_40.hex_47.Thm_Kyprianou_Ch05_killedSubordinatorRealLaplaceAnchorV1
import Theorems.hex_30.hex_eb.Thm_Kyprianou_Ch05_positivePoissonAllTimeMassFiniteV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_25.hex_1f.Thm_Kyprianou_Ch05_finiteMeanMarginalMapMomentV1
import Theorems.hex_28.hex_67.Thm_Kyprianou_Ch05_finiteNonnegativeSumMomentV1
import Theorems.hex_c6.hex_f1.Thm_Kyprianou_Ch05_positivePoissonUnitJumpCampbellV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
/-- Finite mean equals drift plus Levy jump first moment -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hFiniteMean : Integrable (Y (1 : NNReal)) P) :
    ENNReal.ofReal (∫ w, Y 1 w ∂P) =
      ENNReal.ofReal d + ∫⁻ z in Ioi (0 : Real), ENNReal.ofReal z ∂Pi := by
  have hLap : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * (Phi theta - 0)) :=
    fun t theta h => by simpa using hLaplaceLaw t theta h
  have hnu := killedSubordinatorPositiveLevyMeasureV1 0 d Pi Phi hTriplet
  letI : SigmaFinite Pi := hnu.sigmaFinite
  obtain ⟨Lambda,m,Q,K,Z,hQ,hd⟩ := ProbabilityTheory.exists_isPoissonPointFamily
    ((volume : Measure Real).prod Pi)
  letI : MeasurableSpace Lambda := m
  letI : IsProbabilityMeasure Q := hQ
  let J := fun w : Lambda => ∫⁻ z in Ioc (0 : Real) 1 ×ˢ Ioi (0 : Real),
    ENNReal.ofReal z.2 ∂(poissonRandomMeasure K Z w)
  let X := fun (t : NNReal) (w : Lambda) => d * (t : Real) +
    (∫⁻ z in Ioc (0 : Real) (t : Real) ×ˢ Ioi (0 : Real),
      ENNReal.ofReal z.2 ∂(poissonRandomMeasure K Z w)).toReal
  obtain ⟨hX,hMarg⟩ := canonicalPositiveSubordinatorMarginalsV2
    P Y death 0 d Pi Phi hKilled hTriplet hLap Q K Z hd
  obtain ⟨hi,_⟩ := killedSubordinatorRealLaplaceAnchorV1 P Y death 0 d Pi Phi
    hKilled hTriplet hLap
  have hs : ∀ᵐ z ∂Pi, z ∈ Ioi (0 : Real) := by
    rw [ae_iff]
    have he : {z : Real | ¬ z ∈ Ioi (0 : Real)} = Iic 0 := by ext z; simp
    rw [he]
    exact hTriplet.2.2.1
  rw [Measure.restrict_eq_self_of_ae_mem hs] at hi
  have hf : ∀ᵐ w ∂Q, J w ≠ ⊤ := by
    filter_upwards [positivePoissonAllTimeMassFiniteV1 Q Pi K Z hd hi] with w hw
    exact (hw 1).ne
  obtain ⟨hI,hM⟩ := finiteMeanMarginalMapMomentV1 P Q (Y 1) (X 1)
    (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1 1)
    (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 Q X hX 1) (hMarg 1) hFiniteMean
  have hn : 0 ≤ᵐ[P] Y 1 := by
    filter_upwards [hKilled.1.2] with w hw
    have hle := hw (show (0 : NNReal) ≤ 1 by exact bot_le)
    have hz := congrFun hKilled.1.1.start_zero w
    change Y 0 w ≤ Y 1 w at hle
    rw [hz] at hle
    exact hle
  rw [ofReal_integral_eq_lintegral_ofReal hFiniteMean hn, hM]
  have hj : X 1 = fun w => d + (J w).toReal := by funext w; simp [X,J]
  rw [hj, ← ofReal_integral_eq_lintegral_ofReal (hj ▸ hI)
    (Eventually.of_forall fun w => add_nonneg hTriplet.2.1 ENNReal.toReal_nonneg)]
  rw [finiteNonnegativeSumMomentV1 Q J d hTriplet.2.1 hf (hj ▸ hI)]
  rw [positivePoissonUnitJumpCampbellV1 Q Pi K Z hd]
