-- Prove2me | solution 1 for Kyprianou.Ch05.exercise54CorrelatedBivariateQuadrupleLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:37:36.876244+00:00
-- url     : https://prove2.me/submissions/99a5f703-0e2e-4e4e-8cef-59518256c255

import Theorems.hex_64.hex_02.Thm_Kyprianou_Ch05_bivariateLevyMeasureSigmaFiniteV1
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
import Theorems.hex_ea.hex_a9.Thm_Kyprianou_Ch05_pointFamilyNonnegativeTimeKLSBridgeV1GenericV1
import Theorems.hex_53.hex_05.Thm_Kyprianou_Ch05_pointFamilyNonanticipatingFiltrationV1GenericV1
import Theorems.hex_dc.hex_53.Thm_Kyprianou_Ch05_jointlyPredictableENNJumpCompensationGenericV1
import Theorems.hex_8c.hex_a1.Thm_Kyprianou_Ch05_canonicalBivariateQuadrupleWitnessV1
import Mathlib
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Y Xleft Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta dX dY : Real)
    (Pi U : Measure (Real × Real))
    (hBivariate : IsKilledBivariateSubordinator P X Y death eta dX dY Pi)
    (hJointStationary : ∀ s t : NNReal,
      P.map (fun omega : Omega =>
        (X (s+t) omega - X s omega, Y (s+t) omega - Y s omega)) =
      P.map (fun omega : Omega => (X t omega, Y t omega)))
    (hJointIndependent : ∀ (n : Nat) (times : Fin (n+1) → NNReal),
      Monotone times →
      iIndepFun (fun i : Fin n => fun omega : Omega =>
        (X (times i.succ) omega - X (times i.castSucc) omega,
         Y (times i.succ) omega - Y (times i.castSucc) omega)) P)
    (hNoZeroMark : Pi {((0 : Real), (0 : Real))} = 0)
    (hPotential : IsBivariateKilledPotential P X Y death U)
    (hLeftX : IsLeftLimitVersion P X Xleft)
    (hLeftY : IsLeftLimitVersion P Y Yleft) :
  ∀ x : Real, 0 < x →
    ∀ T S B A : Set Real,
      MeasurableSet T → MeasurableSet S →
      MeasurableSet B → MeasurableSet A →
      T ⊆ Set.Ici (0 : Real) → S ⊆ Set.Ici (0 : Real) →
      B ⊆ Set.Icc (0 : Real) x → A ⊆ Set.Ioi (0 : Real) →
      P {omega : Omega |
        PassageFinite Y death x omega ∧
        (X (passageFiniteTime Y death x omega) omega -
          Xleft (passageFiniteTime Y death x omega) omega) ∈ T ∧
        Xleft (passageFiniteTime Y death x omega) omega ∈ S ∧
        (x - Yleft (passageFiniteTime Y death x omega) omega) ∈ B ∧
        (Y (passageFiniteTime Y death x omega) omega-x) ∈ A} =
       bivariateQuadrupleKernel U Pi x T S B A := by
  intro x hx T S B A hT hS hB hA hTp hSp hBp hAp
  have hh := hBivariate
  rcases hh with ⟨_,_,_,_,_,_,_,_,_,hs,hi,_⟩
  letI : SigmaFinite Pi := bivariateLevyMeasureSigmaFiniteV1 Pi hs hNoZeroMark hi
  obtain ⟨Lambda,m,Q,K,Z,hQ,hd⟩ := ProbabilityTheory.exists_isPoissonPointFamily
    ((volume : Measure ℝ).prod Pi)
  letI : MeasurableSpace Lambda := m
  letI : IsProbabilityMeasure Q := hQ
  obtain ⟨N,hN⟩ := pointFamilyNonnegativeTimeKLSBridgeV1GenericV1 Q Pi K Z hd
  obtain ⟨F,hFuture,hF⟩ := pointFamilyNonanticipatingFiltrationV1GenericV1 Q Pi K Z hd N hN
  obtain ⟨psi,hPsi,hL,hR⟩ := canonicalBivariateQuadrupleWitnessV1 P X Y Xleft Yleft
    death eta dX dY Pi U hBivariate hJointStationary hJointIndependent hNoZeroMark
    hPotential hLeftX hLeftY Q K Z hd N hN F hF x hx T S B A hT hS hB hA hTp hSp hBp hAp
  have he : (fun n : ℕ => ∫⁻ w, ∫⁻ z in Icc (0 : ℝ) (n : ℝ) ×ˢ univ,
        psi z.1 z.2 w ∂(N.N w) ∂Q) = (fun n : ℕ => ∫⁻ w, ∫⁻ t in Icc (0 : ℝ) (n : ℝ),
        ∫⁻ z, psi t z w ∂Pi ∂volume ∂Q) := by
    funext n
    have hh := jointlyPredictableENNJumpCompensationGenericV1 Q Pi F N hFuture psi hPsi
      (Real.toNNReal (n : ℝ))
    rw [Real.coe_toNNReal (n : ℝ) (Nat.cast_nonneg n)] at hh
    exact hh
  rw [he] at hL
  exact tendsto_nhds_unique hL hR
