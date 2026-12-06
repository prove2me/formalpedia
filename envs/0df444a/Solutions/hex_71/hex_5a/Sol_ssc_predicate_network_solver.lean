-- Prove2me | solution 1 for ssc_predicate_network_solver
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:33:54.546218+00:00
-- url     : https://prove2.me/submissions/c90733dd-991a-4933-9722-7e57b474a967

import Definitions.hex_be.hex_8f.Def_SscPredicateNetwork
import Theorems.hex_5e.hex_6a.Thm_ssc_d1_full_time
import Theorems.hex_61.hex_95.Thm_ssc_predicate_vertex

open Ssc Ssc.D1 Ssc.PredicateVertex

theorem solution (b : Predicate) (G : PredicateVertex.Gate b) (C D : ℕ) (positive : 0<C) :
    ∃q,∃M : Machine q,∃c p : ℕ,0<c ∧ ∀I : D1.Input,Admissible C D I → I.ell=1 →
      let w := D1.encode I
      let N := I.s+w.length+2
      ∃t,HaltsUsing M w (fun out=>out=PascalTape.digit I.prec (PredicateNetwork.count b I)) t (N^p) ∧
        (t:ℝ)≤(N:ℝ)^p*(2:ℝ)^((c:ℝ)*cspExponent I.s) := by
  obtain ⟨q,M,r,hr,evaluator⟩ := ssc_predicate_vertex b G
  obtain ⟨s,solver,c,p,hc,run⟩ := ssc_d1_full_time C 1 r D positive (by decide) hr M
  refine ⟨s,solver,c,p,hc,?_⟩
  intro I ok ell
  obtain ⟨t,tr,time_⟩ := run I (PredicateVertex.entry b I) ok (evaluator I ell)
  rw [PredicateNetwork.record b I ell] at tr
  exact ⟨t,tr,time_⟩
