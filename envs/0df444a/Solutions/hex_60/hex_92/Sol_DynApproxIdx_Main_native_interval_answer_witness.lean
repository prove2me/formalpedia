-- Prove2me | solution 1 for DynApproxIdx.Main.native_interval_answer_witness
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T00:05:46.705239+00:00
-- url     : https://prove2.me/submissions/11fa4a74-bf19-45b4-8852-e6df7e0b5abc

import Definitions.hex_51.hex_bf.Def_DynApproxIdx_Main_NativeIntervalAnswerWitness

open DynApproxIdx.Main DynApproxIdx.Main.NativeIntervalAnswerWitness

theorem solution : NativeIntervalAnswerWitness.Spec := by
  intro a answer
  change ((ReportingIntervals.seedProbe a.catalog.seeds a.lo a.hi).1 ||
      (ReportingIntervals.nearby a.catalog.cuts a.catalog.edges a.k a.lo a.hi).any
        (NativeIntervalLookup.accept a.kind a.P a.T a.k a.lo a.hi)) = true at answer
  rcases (Bool.or_eq_true_iff.mp answer) with seedHit | edgeHit
  · left
    let j := (TerminalPrefixSearch.seek (Nat.clog 2 (a.catalog.seeds.size+1)) 0
      a.catalog.seeds.size (fun j => decide (a.lo ≤ a.catalog.seeds[j]?.getD 0))).1
    have hprobe : (a.catalog.seeds[j]?).any (fun x => decide (a.lo ≤ x ∧ x ≤ a.hi)) = true := by
      simpa [ReportingIntervals.seedProbe, j] using seedHit
    rcases (Option.any_eq_true (fun x => decide (a.lo ≤ x ∧ x ≤ a.hi)) _).mp hprobe with ⟨x, hx, range⟩
    have hget : a.catalog.seeds[j]? = some x := hx
    have hj : j < a.catalog.seeds.size := by
      by_contra hnot
      have hnone : a.catalog.seeds[j]? = none := Array.getElem?_eq_none_iff.mpr (by omega)
      rw [hnone] at hget
      cases hget
    have range' : a.lo ≤ x ∧ x ≤ a.hi := of_decide_eq_true range
    refine ⟨x, ?_, range'.1, range'.2⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨j, ?_, ?_⟩
    · simpa using hj
    · obtain ⟨hjx, eqx⟩ := Array.getElem?_eq_some_iff.mp hget
      simpa [Array.getElem_toList] using eqx
  · right
    rw [List.any_eq_true] at edgeHit
    rcases edgeHit with ⟨x, hx, hit⟩
    rcases (Bool.and_eq_true_iff.mp hit) with ⟨range, direct⟩
    exact ⟨x, hx, (of_decide_eq_true range).1, (of_decide_eq_true range).2, direct⟩
