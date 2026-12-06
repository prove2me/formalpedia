-- Prove2me | solution 1 for ssc_predicate_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:56.032537+00:00
-- url     : https://prove2.me/submissions/64ef52d7-2ba3-4e0a-95da-d58219c87dcc

import Definitions.hex_5b.hex_e4.Def_SscPredicateVertex
import Definitions.hex_10.hex_fa.Def_SscVisitClock
import Theorems.hex_a5.hex_92.Thm_ssc_tm_tape_task

open Ssc Ssc.D1 Ssc.PredicateVertex Ssc.TapeTask Ssc.WordCode

theorem solution (b : Predicate) (G : PredicateVertex.Gate b) :
    ∃q,∃M : Machine q,∃d,0<d ∧ ∀I : D1.Input,I.ell=1 → Evaluates M 1 d I (PredicateVertex.entry b I) := by
  obtain ⟨e,run⟩ := transformRun (columns b G)
  obtain ⟨q,M,d,compile⟩ := ssc_tm_tape_task (transform (columns b G)) e
  refine ⟨q,M,4*d+1,Nat.zero_lt_succ _,?_⟩
  intro I one
  let N := I.s+(D1.encode I).length+2
  let H := N^4
  intro v args arity
  let w := query I v args
  have big : 2≤N := by dsimp [N]; omega
  have inputSize := QueryLayout.size I v args arity
  change w.length≤3*(D1.encode I).length+2 at inputSize
  have nSize : (D1.encode I).length+2≤N := by dsimp [N]; omega
  have cube : 8≤N^3 := (by decide : 8≤2^3).trans (Nat.pow_le_pow_left big 3)
  have slack := Nat.mul_le_mul_right N cube
  change 8*N≤N^3*N at slack
  have rawFits : (w.flatMap symbolBits).length≤H := by
    rw [show (w.flatMap symbolBits).length=2*w.length from VertexProof.stream_length w]
    change _≤N^4; rw [pow_succ]; omega
  have high : 2≤H := by change 2≤N^4; rw [pow_succ]; omega
  have fits : w.length≤H := by change _≤N^4; rw [pow_succ]; omega
  have result := run H (threeWords (w.flatMap symbolBits) [] []) high (RecursiveDriver.fit3 rawFits (Nat.zero_le _) (Nat.zero_le _))
  obtain ⟨t,time_,halt⟩ := compile w H 0 (PredicateVertex.value b (w.flatMap symbolBits)) high fits (QueryLayout.clean I v args) result
  have answer := PredicateVertex.output b I v args one
  change PredicateVertex.value b (w.flatMap symbolBits)=_ at answer
  rw [answer] at halt
  have lift_ : H^d≤N^(4*d+1) := by 
    change (N^4)^d≤_; rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  refine ⟨t,VisitClock.tape halt lift_,?_⟩
  have cap : t≤N^(4*d+1) := by simpa using time_.trans (Nat.mul_le_mul_right (2^0) lift_)
  have realCap : (t:ℝ)≤(N:ℝ)^(4*d+1) := by exact_mod_cast cap
  have powBound := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) (show 0≤(1:ℝ)*(I.s:ℝ)^(9/10:ℝ) by positivity)
  exact realCap.trans (le_mul_of_one_le_right (by positivity) (by simpa using powBound))
