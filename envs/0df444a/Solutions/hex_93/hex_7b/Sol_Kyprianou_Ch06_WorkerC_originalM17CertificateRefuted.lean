-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.originalM17CertificateRefuted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:37:56.981129+00:00
-- url     : https://prove2.me/submissions/708f3895-d52f-40bb-8ba6-91b90e495706

import Definitions.hex_0f.hex_f8.Def_Kyprianou_Ch06_Result610CertificateV2
import Theorems.hex_0a.hex_77.Thm_Kyprianou_Ch06_WorkerC_completeExponentialMarkSpace
import Theorems.hex_28.hex_c2.Thm_Kyprianou_Ch06_WorkerC_negativeDriftMarkedClockWitness
import Theorems.hex_0e.hex_4f.Thm_Kyprianou_Ch06_WorkerC_rawProductCannotSupportBivariateSubordinator
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- The original raw-product certificate has a complete negative-drift
countermodel satisfying every premise of the published statement. -/
theorem solution : ¬ certificate_result_6_10_v2 := by
  intro h
  obtain ⟨Omega,m,P,hP,hC,M,hM,ht,hi⟩ :=
    Kyprianou.Ch06.WorkerC.completeExponentialMarkSpace
  letI : MeasurableSpace Omega := m
  letI : IsProbabilityMeasure P := hP
  letI : P.IsComplete := hC
  obtain ⟨hX,hL,hComplete,hAdapt,hInd,hbounded,hzero⟩ :=
    Kyprianou.Ch06.WorkerC.negativeDriftMarkedClockWitness P M hM ht hi
  let X : NNReal → Omega → Real := fun t _ => -(t : Real)
  let L : NNReal → Omega → NNReal := fun _ w => M 0 w
  let F : NNReal → MeasurableSpace Omega := fun _ => m
  have hh := h P F X L hX hL hComplete hAdapt hInd
  rcases hh.2.2.2.2.2 hbounded with h0 | hkill
  · exact zero_ne_one (hzero.symm.trans h0.1)
  · obtain ⟨q,hq,hsurv,Q,hQ,hsub,rest⟩ := hkill
    letI : IsProbabilityMeasure Q := hQ
    exact Kyprianou.Ch06.WorkerC.rawProductCannotSupportBivariateSubordinator Q hsub
