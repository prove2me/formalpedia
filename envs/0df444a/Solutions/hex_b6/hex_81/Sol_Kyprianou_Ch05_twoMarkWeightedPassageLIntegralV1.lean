-- Prove2me | solution 1 for Kyprianou.Ch05.twoMarkWeightedPassageLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:24:29.348886+00:00
-- url     : https://prove2.me/submissions/b026d83d-f5ea-4c8f-b845-f68a6ab620cc

import Theorems.hex_70.hex_e7.Thm_Kyprianou_Ch05_positivePassageMomentDoubleIntegralV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Weighted jump passage moment equals the exponential crossing double integral. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    [SigmaFinite Pi] [SigmaFinite (U 0)]
    (x q beta gamma : Real) (hx : 0 < x) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    ENNReal.ofReal (Real.exp (-q*x)*jointFirstPassageMoment P Y Yleft death beta gamma x true) =
      ∫⁻ v, ∫⁻ z, if 0 ≤ v ∧ v ≤ x ∧ x < v+z then
        ENNReal.ofReal (Real.exp (-q*x-beta*v-gamma*(v+z-x))) else 0 ∂Pi ∂(U 0) := by
  classical
  let F : Real × Real → ENNReal := fun p =>
    if 0 ≤ p.1 ∧ p.1 ≤ x ∧ x < p.1+p.2 then
      ENNReal.ofReal (Real.exp (-beta*p.1-gamma*(p.1+p.2-x))) else 0
  have hF : Measurable F := by
    apply Measurable.ite
    · exact (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))
    · fun_prop
    · exact measurable_const
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
    positivePassageMomentDoubleIntegralV1 P Y Yleft death d Pi Phi U hKilled hTriplet
      hLaplaceLaw hLeft hPotential x beta gamma hx hb hg hfin]
  change ENNReal.ofReal (Real.exp (-q*x)) * (∫⁻ v, ∫⁻ z, F (v,z) ∂Pi ∂(U 0)) = _
  rw [← lintegral_const_mul _ (hF.lintegral_prod_right' (ν := Pi))]
  apply lintegral_congr
  intro v
  have hm : Measurable (fun z : Real => F (v,z)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro z
  by_cases h : 0 ≤ v ∧ v ≤ x ∧ x < v+z
  · simp only [F,if_pos h]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  · simp [F,h]
