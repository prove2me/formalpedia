-- Prove2me | solution 1 for ssc_d1_boolean_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:04.343139+00:00
-- url     : https://prove2.me/submissions/8f12cb52-6860-40d0-84a6-49c88051bf27

import Definitions.hex_2b.hex_2b.Def_SscBooleanLift
import Theorems.hex_23.hex_9b.Thm_ssc_d1_boolean_ports
import Theorems.hex_d3.hex_40.Thm_ssc_d1_boolean_record


theorem solution (density A b : ℕ) {q : ℕ} (evalM : Ssc.Machine q)
    (backend : Ssc.D1.Solver (density+1) A b (density+1) evalM)
    (evaluator : ∀ (s prec l r e : ℕ) (G : Ssc.Network l r e),
      Ssc.D1.Evaluates evalM A b (Ssc.D1.booleanLift s prec G) (Ssc.D1.booleanEntry s prec G)) :
    Ssc.TensorSolver density := by
  obtain ⟨states,M,c,d,hc,solve⟩ := backend
  refine ⟨states,M,c,d,hc,?_⟩
  intro s prec l r e G hs hprec hpC hvers hedges hl hr
  have count : density ≤ (s+2)^density := by
    calc
      density ≤ 2^density := (Nat.lt_two_pow_self).le
      _ ≤ (s+2)^density := Nat.pow_le_pow_left (by omega) _
  have bound : density*s ≤ (s+2)^(density+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul count (by omega)
  have widen : density*s ≤ (density+1)*s := Nat.mul_le_mul_right _ (by omega)
  let I := Ssc.D1.booleanLift s prec G
  have adm : Ssc.D1.Admissible (density+1) (density+1) I :=
    ssc_d1_boolean_ports s prec _ _ G hs hprec (hpC.trans widen) (hedges.trans widen) (hvers.trans bound) hl hr
  obtain ⟨t,run,time⟩ := solve I (Ssc.D1.booleanEntry s prec G) adm (evaluator s prec l r e G)
  refine ⟨t,?_,?_⟩
  · obtain ⟨cfg,pos,lo,hi,out,after,halt,read,equal,bounds⟩ := run
    exact ⟨cfg,pos,lo,hi,out,after,halt,read,equal.symm ▸ ssc_d1_boolean_record s prec G,bounds⟩
  · have tape : Ssc.D1.encode I = Ssc.encodeNetwork s prec G := rfl
    change (t:ℝ) ≤ ((s+(Ssc.D1.encode I).length+2:ℕ):ℝ)^d *
      (2:ℝ)^((c:ℝ)*Ssc.cspExponent s) at time
    rw [tape, mul_comm] at time
    exact time
