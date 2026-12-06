-- Prove2me | solution 1 for ssc_local_predicate_workflow
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:34:36.937279+00:00
-- url     : https://prove2.me/submissions/edde9a41-61f6-4c1f-86bf-6bc79bca7414

import Definitions.hex_6d.hex_9d.Def_SscNativeTask
import Definitions.hex_be.hex_8f.Def_SscPredicateNetwork
import Theorems.hex_71.hex_5a.Thm_ssc_predicate_network_solver
import Theorems.hex_b8.hex_89.Thm_ssc_tm_native_task

open Ssc Ssc.D1 Ssc.PredicateVertex Ssc.TapeTask

theorem solution (b : Predicate) (G : PredicateVertex.Gate b) (C D : ℕ) (positive : 0<C) :
    ∃P : TapeTask.Program,∃e c : ℕ,0<c ∧ ∀(I : D1.Input) (ctx : List Bool) (B : ℕ),
      Admissible C D I → I.ell=1 → 2≤B → ctx.length≤B →
      I.s+(D1.encode I).length+2≤B → (NativeStack.bodyBits (D1.encode I)).length≤B →
      let fee := 2^⌈(c:ℝ)*cspExponent I.s⌉₊
      Executes P e B fee (threeWords ctx (NativeStack.bodyBits (D1.encode I)) [])
        (threeWords ctx (PascalTape.digit I.prec (PredicateNetwork.count b I)) []) := by
  obtain ⟨q,M,c,p,hc,run⟩ := ssc_predicate_network_solver b G C D positive
  obtain ⟨e,call⟩ := ssc_tm_native_task M p
  refine ⟨NativeTask.program M,e,c,hc,?_⟩
  intro I ctx B ok ell big space h cap fee
  let w := D1.encode I
  let N := I.s+w.length+2
  obtain ⟨t,halt,time_⟩ := run I ok ell
  have poly : N^p≤B^p := Nat.pow_le_pow_left h _
  have realFee : (2:ℝ)^((c:ℝ)*cspExponent I.s)≤(fee:ℝ) := by
    change _≤((2^⌈(c:ℝ)*cspExponent I.s⌉₊:ℕ):ℝ)
    push_cast
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have realPoly : (N:ℝ)^p≤(B:ℝ)^p := by exact_mod_cast poly
  have limit : t≤B^p*fee := by
    have bound := time_.trans (mul_le_mul realPoly realFee (by positivity) (by positivity))
    exact_mod_cast bound
  obtain ⟨out,rfl,executed⟩ := call ctx w _ big (Nat.two_pow_pos _) space cap halt limit poly
  exact executed
