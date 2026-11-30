-- Prove2me | solution 1 for MetricMSO.decide_machine_of_count
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:09:27.951728+00:00
-- url     : https://prove2.me/submissions/2db90f98-cf6d-4249-a7d6-10a081ec0eee

import Mathlib
import Theorems.hex_1b.hex_18.Thm_MetricMSO_assignmentFamily_count_bits
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords

namespace MetricMSO

open HMBinPacking (OutputsWithin)
open ExponomialAssortment.FPTAS (encodeNat)
open OAI.ExactQuantumFactoring.BitStackProgram

private abbrev Word := List Bool
private abbrev Machine := Turing.TM2ComputableAux Bool Bool

private theorem within_mono {M : Machine} {x y : Word} {s t : ℕ}
    (h : OutputsWithin M x y s) (hle : s ≤ t) : OutputsWithin M x y t := by
  obtain ⟨w⟩ := h
  exact ⟨⟨⟨w.steps, w.evals_in_steps⟩, w.steps_le_m.trans hle⟩⟩

/-- Replace the first bit with a fixed word, leaving the remaining input on the same stack. -/
private noncomputable def retag (tag : Word) :
    Procedure (fun x : Word => false :: x) (fun x => tag ++ x) id where
  K := Unit
  finiteK := inferInstance
  decideK := inferInstance
  input := ()
  output := ()
  program := .cases () .skip (pushWord () tag) .skip
  bound := Polynomial.C (tag.length + 2)
  runs x := by
    refine ⟨tag.length + 1 + 1, by simp [Nat.add_assoc], ?_⟩
    apply Runs.cases_false (xs := x) (by simp [singletonStore])
    simpa [singletonStore] using pushWord_runs () tag (singletonStore () x)

private theorem encodeNat_head (n : ℕ) :
    (encodeNat n).headD false = decide (0 < n) := by
  cases n with
  | zero => rfl
  | succ n =>
    have hp : 0 < (n+1).bits.length := by rw [Nat.size_eq_bits_len, Nat.size_pos]; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    simp [encodeNat, hk, List.replicate_succ]

/-- A single decision machine can call any counting machine. The additive cost includes both
copies at the machine interfaces and disposal of the complete binary count. -/
private theorem certified_decide_machine_of_count (C : Machine) :
    ∃ D : Machine, ∀ (I : Instance) (rV rE : ℕ) (φ : Formula) (w : Weights I rV rE),
      IsFormulaIn φ rV rE → ∀ (out : Word) (t : ℕ),
      CorrectAnswer .count I φ rV rE w out →
      OutputsWithin C (encodeInput .count I φ rV rE w) out t →
      ∃ ans, CorrectAnswer .decide I φ rV rE w ans ∧
        OutputsWithin D (encodeInput .decide I φ rV rE w) ans
          (t + 40 * ((encodeInput .decide I φ rV rE w).length + 1)^2) := by
  classical
  let tag := encodeNat Task.count.index
  obtain ⟨P,hP⟩ := BinaryTM2.run_bitstack_procedure (retag tag)
  obtain ⟨H,hH⟩ := BinaryTM2.run_bitstack_procedure Procedure.head
  obtain ⟨PC,hPC⟩ := BinaryTM2.compose_outputs_within P C
  obtain ⟨D,hD⟩ := BinaryTM2.compose_outputs_within PC H
  refine ⟨D, ?_⟩
  intro I rV rE φ w hForm out t hcorrect hrun
  let tail := encodeInstance I ++ φ.encode ++ encodeNat rV ++ encodeNat rE
  have hd : encodeInput .decide I φ rV rE w = false :: tail := by
    simp [encodeInput, Task.weighted, tail, List.append_assoc]
    rfl
  have hc : encodeInput .count I φ rV rE w = tag ++ tail := by
    simp [encodeInput, Task.weighted, tail, tag, List.append_assoc]
  have taglen : tag.length = 5 := rfl
  have hp : OutputsWithin P (encodeInput .decide I φ rV rE w)
      (encodeInput .count I φ rV rE w) 8 := by
    rw [hd,hc]
    simpa [retag,taglen] using hP tail
  have hh : OutputsWithin H out [out.headD false] (2*out.length+4) := by
    simpa [Procedure.head, Procedure.boolCode, Nat.add_assoc] using hH out
  have hlen : out.length ≤ 2 * (encodeInput .decide I φ rV rE w).length^2 + 3 := by
    change out = encodeNat (Sol I φ rV rE).ncard at hcorrect
    rw [hcorrect]
    exact assignmentFamily_count_bits hForm .decide w _
  refine ⟨[out.headD false], ?_, ?_⟩
  · change out = encodeNat (Sol I φ rV rE).ncard at hcorrect
    have hn : 0 < (Sol I φ rV rE).ncard ↔ (Sol I φ rV rE).Nonempty := Set.ncard_pos (Set.toFinite _)
    simp only [CorrectAnswer, hcorrect, encodeNat_head, hn]
  · apply within_mono (hD _ _ _ _ _ (hPC _ _ _ _ _ hp hrun) hh)
    have lenc : (encodeInput .count I φ rV rE w).length =
        (encodeInput .decide I φ rV rE w).length + 4 := by
      rw [hd,hc,List.length_cons,List.length_append,taglen]; omega
    rw [lenc]
    nlinarith [Nat.zero_le ((encodeInput .decide I φ rV rE w).length)]

end MetricMSO

open MetricMSO
open HMBinPacking (OutputsWithin)

theorem solution (C : (Turing.TM2ComputableAux Bool Bool)) :
    ∃ D : (Turing.TM2ComputableAux Bool Bool), ∀ (I : Instance) (rV rE : ℕ) (φ : Formula) (w : Weights I rV rE),
      IsFormulaIn φ rV rE → ∀ (out : (List Bool)) (t : ℕ),
      CorrectAnswer .count I φ rV rE w out →
      OutputsWithin C (encodeInput .count I φ rV rE w) out t →
      ∃ ans, CorrectAnswer .decide I φ rV rE w ans ∧
        OutputsWithin D (encodeInput .decide I φ rV rE w) ans
          (t + 40 * ((encodeInput .decide I φ rV rE w).length + 1)^2) := by
  apply MetricMSO.certified_decide_machine_of_count <;> assumption
