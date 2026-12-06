-- Prove2me | solution 1 for ssc_d1_machine_packing_plan
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:12.901485+00:00
-- url     : https://prove2.me/submissions/c88781d8-ec9c-4dc4-8a1c-847ad4e2ffce

import Definitions.hex_0f.hex_13.Def_SscPackingPlanMachine
import Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

/-- The polynomial-time preprocessing at a recursive contraction node computes both vertex
label lists and the numerical packet key and oriented slot of every real edge. -/
theorem solution :
    ∃ (states : ℕ) (M : Machine states) (D : ℕ),0<D ∧
      ∀ {l r e a : ℕ} (ends : Fin e→Fin l×Fin r),packetCopies e a*4096^a*2^a≤3*e →
        let word := PackingPlanMachine.request a l r (PackingChoice.graph ends (ColorSweep.initial l r (64^a)))
        let N := (word.map Ssc.bit).length+2
        ∃ t≤N^D,HaltsUsing M (word.map Ssc.bit) (fun bits=>bits=PackingPlanMachine.answer (a:=a) ends) t (N^D) := by
  obtain ⟨q,M,D,pos,run⟩ := ssc_tm_binary_function PackingPlanMachine.compute
  refine ⟨q,M,D,pos,?_⟩
  intro l r e a ends fit
  let x := PackingPlanMachine.request a l r (PackingChoice.graph ends (ColorSweep.initial l r (64^a)))
  obtain ⟨t,le,ht⟩ := run x
  have out : PackingPlanMachine.reply x=PackingPlanMachine.answer (a:=a) ends := PackingPlanMachine.result ends fit
  rw [out] at ht
  exact ⟨t,le,ht⟩
