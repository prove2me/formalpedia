-- Prove2me | solution 1 for Kyprianou.Ch05.twoMarkCrossingTonelliV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:02:46.345722+00:00
-- url     : https://prove2.me/submissions/2ffa62fc-ece2-4299-9fd3-45b0a906dc26

import Theorems.hex_ce.hex_ef.Thm_Kyprianou_Ch05_twoMarkExponentialCrossingIntervalV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Tonelli factorisation for the two marked exponential crossing integral. -/
theorem solution (U Pi : Measure Real) [SigmaFinite U] [SigmaFinite Pi]
    (hU : ∀ᵐ v ∂U, 0 ≤ v) (hPi : ∀ᵐ z ∂Pi, 0 < z)
    (q beta gamma : Real) (hgq : gamma < q) :
    (∫⁻ x in Ioi (0 : Real), ∫⁻ v, ∫⁻ z, if 0 ≤ v ∧ v ≤ x ∧ x < v+z then
      ENNReal.ofReal (Real.exp (-q*x-beta*v-gamma*(v+z-x))) else 0 ∂Pi ∂U) =
      (∫⁻ v, ENNReal.ofReal (Real.exp (-(q+beta)*v)) ∂U) *
        (∫⁻ z, ENNReal.ofReal ((Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma)) ∂Pi) := by
  classical
  let L := volume.restrict (Ioi (0 : Real))
  let F : Real × Real × Real → ENNReal := fun p =>
    if 0 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 < p.2.1+p.2.2 then
      ENNReal.ofReal (Real.exp (-q*p.1-beta*p.2.1-gamma*(p.2.1+p.2.2-p.1))) else 0
  have hF : Measurable F := by
    apply Measurable.ite
    · exact (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
          (measurableSet_lt measurable_fst
            ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))))
    · fun_prop
    · exact measurable_const
  change (∫⁻ x, ∫⁻ v, ∫⁻ z, F (x,v,z) ∂Pi ∂U ∂L) = _
  have he (x : Real) : (∫⁻ v, ∫⁻ z, F (x,v,z) ∂Pi ∂U) =
      ∫⁻ p, F (x,p) ∂U.prod Pi := by
    symm
    exact lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [he]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hp : ∀ᵐ p ∂U.prod Pi, 0 ≤ p.1 ∧ 0 < p.2 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))).2
    filter_upwards [hU] with v hv
    filter_upwards [hPi] with z hz
    exact ⟨hv,hz⟩
  have hh : ∀ᵐ p ∂U.prod Pi, (∫⁻ x, F (x,p) ∂L) =
      ENNReal.ofReal (Real.exp (-(q+beta)*p.1)) *
      ENNReal.ofReal ((Real.exp (-gamma*p.2)-Real.exp (-q*p.2))/(q-gamma)) := by
    filter_upwards [hp] with p hp
    exact twoMarkExponentialCrossingIntervalV1 q beta gamma p.1 p.2 hgq hp.1 hp.2
  rw [lintegral_congr_ae hh]
  rw [lintegral_prod _ (by fun_prop : Measurable (fun p : Real × Real =>
    ENNReal.ofReal (Real.exp (-(q+beta)*p.1)) *
      ENNReal.ofReal ((Real.exp (-gamma*p.2)-Real.exp (-q*p.2))/(q-gamma)))).aemeasurable]
  simp_rw [lintegral_const_mul _ (by fun_prop : Measurable (fun z : Real =>
    ENNReal.ofReal ((Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma))))]
  exact lintegral_mul_const _ (by fun_prop)
