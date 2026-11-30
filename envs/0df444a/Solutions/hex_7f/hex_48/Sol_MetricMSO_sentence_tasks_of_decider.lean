-- Prove2me | solution 1 for MetricMSO.sentence_tasks_of_decider
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:29:47.741134+00:00
-- url     : https://prove2.me/submissions/5db8c8cb-b691-4081-949b-0e4d1692067e

import Mathlib
import Definitions.hex_37.hex_db.Def_MetricMSO_encodeInput
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords

namespace MetricMSO

open HMBinPacking (OutputsWithin)
open ExponomialAssortment.FPTAS (encodeNat encodeInt)
open OAI.ExactQuantumFactoring.BitStackProgram

private abbrev Word := List Bool
private abbrev Machine := Turing.TM2ComputableAux Bool Bool

private def taskTag (s : Task) := encodeNat s.index

private def prefixProgram : Word → Program Unit → Program Unit
  | [], p => p
  | false::xs, p => .cases () .skip (prefixProgram xs p) .skip
  | true::xs, p => .cases () .skip .skip (prefixProgram xs p)

private theorem prefix_run (pre : Word) {p : Program Unit} {a b : Word} {c : ℕ}
    (h : Runs p (singletonStore () a) (singletonStore () b) c) :
    Runs (prefixProgram pre p) (singletonStore () (pre ++ a)) (singletonStore () b) (c+pre.length) := by
  induction pre with
  | nil => simpa [prefixProgram] using h
  | cons bit pre ih =>
    cases bit
    · rw [List.length_cons,← Nat.add_assoc]
      apply Runs.cases_false (xs := pre++a) (by simp [singletonStore])
      simpa [singletonStore] using ih
    · rw [List.length_cons,← Nat.add_assoc]
      apply Runs.cases_true (xs := pre++a) (by simp [singletonStore])
      simpa [singletonStore] using ih

private noncomputable def retagPrefix (old new : Word) :
    Procedure (fun w : Word => old++w) (fun w => new++w) id where
  K := Unit
  finiteK := inferInstance
  decideK := inferInstance
  input := ()
  output := ()
  program := prefixProgram old (pushWord () new)
  bound := Polynomial.C (new.length+1+old.length)
  runs w := by
    refine ⟨new.length+1+old.length,by simp,?_⟩
    apply prefix_run
    simpa [singletonStore] using pushWord_runs () new (singletonStore () w)

private def sentenceAnswer (s : Task) (b : Bool) : Word :=
  match s with
  | .decide => [b]
  | .minimize | .maximize => if b then true :: encodeInt 0 else [false]
  | .count | .countMin | .countMax => encodeNat b.toNat

private lemma sentenceAnswer_length (s : Task) (b : Bool) : (sentenceAnswer s b).length ≤ 3 := by
  cases s <;> cases b <;> decide

private noncomputable def convertBit (s : Task) :
    Procedure (fun b : Bool => [b]) (sentenceAnswer s) id where
  K := Unit
  finiteK := inferInstance
  decideK := inferInstance
  input := ()
  output := ()
  program := .cases () .skip (pushWord () (sentenceAnswer s false)) (pushWord () (sentenceAnswer s true))
  bound := Polynomial.C 5
  runs b := by
    refine ⟨(sentenceAnswer s b).length+1+1,?_,?_⟩
    · have h := sentenceAnswer_length s b
      simp only [Polynomial.eval_C]
      omega
    · cases b
      · apply Runs.cases_false (xs := []) (by simp [singletonStore])
        simpa [singletonStore] using pushWord_runs () (sentenceAnswer s false) (singletonStore () [])
      · apply Runs.cases_true (xs := []) (by simp [singletonStore])
        simpa [singletonStore] using pushWord_runs () (sentenceAnswer s true) (singletonStore () [])

private lemma sentenceAnswer_correct (s : Task) (I : Instance) (φ : Formula) (w : Weights I 0 0) :
    CorrectAnswer s I φ 0 0 w (sentenceAnswer s (by classical exact decide (Sol I φ 0 0).Nonempty)) := by
  classical
  have hw (A : Assignment I 0 0) : weight w A = 0 := by simp [weight]
  have hcode (A : Assignment I 0 0) : encodeAssignment A = [] := by simp [encodeAssignment]
  have hmin : MinSol I φ 0 0 w = Sol I φ 0 0 := by ext; simp [MinSol,hw]
  have hmax : MaxSol I φ 0 0 w = Sol I φ 0 0 := by ext; simp [MaxSol,hw]
  by_cases hs : (Sol I φ 0 0).Nonempty
  · obtain ⟨A,hA⟩ := hs
    have hsingle : Sol I φ 0 0 = {A} := by
      ext B
      have he : B = A := Subsingleton.elim _ _
      subst B
      simpa using hA
    cases s <;> simp [sentenceAnswer,CorrectAnswer,hmin,hmax,hsingle,hw,hcode]
  · have he := Set.not_nonempty_iff_eq_empty.mp hs
    cases s <;> simp [sentenceAnswer,CorrectAnswer,hmin,hmax,he]

private lemma empty_weights (I : Instance) (w : Weights I 0 0) : encodeWeights w = [] := by
  classical
  simp [encodeWeights]

/-- For closed sentences one decision run suffices for each of the six published tasks,
including optimal witnesses and optimal multiplicities. -/
private theorem certified_sentence_tasks_of_decider (D : Turing.TM2ComputableAux Bool Bool) (task : Task) :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ (I : Instance) (φ : Formula) (w : Weights I 0 0)
      (out : List Bool) (t : ℕ), CorrectAnswer .decide I φ 0 0 w out →
      OutputsWithin D (encodeInput .decide I φ 0 0 w) out t →
      ∃ ans, CorrectAnswer task I φ 0 0 w ans ∧
        OutputsWithin M (encodeInput task I φ 0 0 w) ans
          (t + 2*(encodeInput task I φ 0 0 w).length + 32) := by
  classical
  obtain ⟨P,hP⟩ := BinaryTM2.run_bitstack_procedure (retagPrefix (taskTag task) (taskTag .decide))
  obtain ⟨K,hK⟩ := BinaryTM2.run_bitstack_procedure (convertBit task)
  obtain ⟨PD,hPD⟩ := BinaryTM2.compose_outputs_within P D
  obtain ⟨M,hM⟩ := BinaryTM2.compose_outputs_within PD K
  refine ⟨M,?_⟩
  intro I φ w out t hyes hd
  let tail := encodeInstance I ++ φ.encode ++ encodeNat 0 ++ encodeNat 0
  have enc (s : Task) : encodeInput s I φ 0 0 w = taskTag s ++ tail := by
    simp [encodeInput,empty_weights,taskTag,tail,List.append_assoc]
  let b := decide (Sol I φ 0 0).Nonempty
  have hb : out = [b] := hyes
  subst out
  have hlen : (taskTag task).length ≤ 7 := by cases task <;> decide
  have hl : (taskTag .decide).length = 1 := rfl
  have pd : OutputsWithin P (encodeInput task I φ 0 0 w) (encodeInput .decide I φ 0 0 w)
      (1+1+(taskTag task).length+1) := by
    rw [enc,enc]
    simpa [retagPrefix,hl] using hP tail
  have hk : OutputsWithin K [b] (sentenceAnswer task b) 6 := by
    simpa [convertBit] using hK b
  obtain ⟨run⟩ := hM _ _ _ _ _ (hPD _ _ _ _ _ pd hd) hk
  refine ⟨sentenceAnswer task b,sentenceAnswer_correct task I φ w,
    ⟨⟨⟨run.steps,run.evals_in_steps⟩,run.steps_le_m.trans ?_⟩⟩⟩
  simp only [enc,List.length_append,hl,List.length_singleton]
  omega

end MetricMSO

open MetricMSO
open HMBinPacking (OutputsWithin)

theorem solution (D : Turing.TM2ComputableAux Bool Bool) (task : Task) :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ (I : Instance) (φ : Formula) (w : Weights I 0 0)
      (out : List Bool) (t : ℕ), CorrectAnswer .decide I φ 0 0 w out →
      OutputsWithin D (encodeInput .decide I φ 0 0 w) out t →
      ∃ ans, CorrectAnswer task I φ 0 0 w ans ∧
        OutputsWithin M (encodeInput task I φ 0 0 w) ans
          (t + 2*(encodeInput task I φ 0 0 w).length + 32) := by
  apply MetricMSO.certified_sentence_tasks_of_decider <;> assumption
