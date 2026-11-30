-- Prove2me | solution 1 for O3.anchorPrefixMethod_admissible_anchor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:31.75073+00:00
-- url     : https://prove2.me/submissions/8564a896-4cc9-41e8-9787-61316ef88046

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
import Theorems.hex_37.hex_62.Thm_O3_anchorPrefixMethod_anchor_run_of_runAnchor
import Theorems.hex_cb.hex_11.Thm_O3_runAnchor_acceptedPoint_queried
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_b1.hex_d1.Thm_O3_anchor
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_1b.hex_b5.Thm_O3_traceExact_append
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution
    {p : ℝ} (P : AdmissibleInstance d p)
    (hlarge : P.eps < lpNorm (conjugateExponent p) (P.grad P.x0)) :
    let N := Nat.ceil (Real.logb 2 (P.L / P.M0))
    ∃ ar result,
      runAnchor P.oracle P.anchorConfig (1 + N) 0 [] = some ar ∧
      (anchorPrefixMethod d).run P.oracle P.methodInput ((1 + N) + 2) =
        some result ∧
      result.returned = ar.acceptedPoint ∧
      result.queries = [P.oracle.observe P.x0] ++ ar.observations ∧
      result.callCount = 1 + ar.observations.length ∧
      TraceExact P.oracle result.queries ∧
      result.returnedWasQueried ∧
      ar.acceptedScale < 2 * P.L ∧
      ar.acceptedRadius ≤ 2 * P.radius ∧
      ar.observations.length ≤ 1 + N := by
  dsimp only
  obtain ⟨ar, har, hscale, hradius, hpoint, htest, hscaleBound,
      hradiusBound, hcalls, htrace⟩ := anchor p d P hlarge
  let result : RunResult d :=
    { returned := ar.acceptedPoint
      queries := [P.oracle.observe P.x0] ++ ar.observations }
  have hcfg : anchorPrefixConfig P.methodInput
      (P.oracle.value P.methodInput.x0)
      (P.oracle.gradient P.methodInput.x0)
      (lpNorm (conjugateExponent P.methodInput.p)
        (P.oracle.gradient P.methodInput.x0)) =
      P.anchorConfig := by
    rfl
  have har' : runAnchor P.oracle
      (anchorPrefixConfig P.methodInput
        (P.oracle.value P.methodInput.x0)
        (P.oracle.gradient P.methodInput.x0)
        (lpNorm (conjugateExponent P.methodInput.p)
          (P.oracle.gradient P.methodInput.x0)))
      (1 + Nat.ceil (Real.logb 2 (P.L / P.M0))) 0 [] = some ar := by
    rw [hcfg]
    exact har
  have hmethod := anchorPrefixMethod_anchor_run_of_runAnchor P.oracle
    P.methodInput
    (by simpa [AdmissibleInstance.methodInput, AdmissibleInstance.oracle] using hlarge)
    (anchorFuel := 1 + Nat.ceil (Real.logb 2 (P.L / P.M0))) (ar := ar) har'
  refine ⟨ar, result, har, ?_, rfl, rfl, ?_, ?_, ?_, hscaleBound,
    hradiusBound, hcalls⟩
  · simpa [result, AdmissibleInstance.methodInput] using hmethod
  · simp [result, RunResult.callCount]
    omega
  · apply traceExact_append
    · intro o ho
      simp only [List.mem_singleton] at ho
      subst o
      rfl
    · exact htrace
  · obtain ⟨o, ho, hopoint⟩ :=
      runAnchor_acceptedPoint_queried P.oracle P.anchorConfig har
    unfold RunResult.returnedWasQueried
    change ar.acceptedPoint ∈
      (P.oracle.observe P.x0 :: ar.observations).map Observation.point
    simp only [List.map_cons, List.mem_cons]
    exact Or.inr (List.mem_map.mpr ⟨o, ho, hopoint⟩)
end O3
