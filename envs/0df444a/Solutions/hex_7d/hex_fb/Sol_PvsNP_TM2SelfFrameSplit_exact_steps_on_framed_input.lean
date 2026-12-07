-- Prove2me | solution 1 for PvsNP.TM2SelfFrameSplit.exact_steps_on_framed_input
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T07:58:55.661805+00:00
-- url     : https://prove2.me/submissions/d7305bbc-d6a3-4871-8185-0f7b0a21b4b9

import Definitions.hex_38.hex_0c.Def_PvsNP_TM2SelfFrameSplit

set_option autoImplicit false

open Turing Turing.MultiTapeTM PvsNP.TM2SelfFrameSplit

namespace PvsNP.StockSingleTapeTime

open Function

def Steps {A : Type*} (f : A → Option A) (n : ℕ) (a b : A) : Prop :=
  (fun x : Option A => x.bind f)^[n] (some a) = some b

theorem Steps.refl {A : Type*} (f : A → Option A) (a : A) : Steps f 0 a a := rfl

theorem Steps.one {A : Type*} {f : A → Option A} {a b : A} (h : f a = some b) :
    Steps f 1 a b := by simpa [Steps] using h

theorem Steps.trans {A : Type*} {f : A → Option A} {a b c : A} {m n : ℕ}
    (h : Steps f m a b) (g : Steps f n b c) : Steps f (m+n) a c := by
  unfold Steps at *
  rw [Nat.add_comm,iterate_add_apply,h,g]

end PvsNP.StockSingleTapeTime

namespace PvsNP.TM2SelfFrameSplit

open Turing Turing.MultiTapeTM

open PvsNP.StockSingleTapeTime (Steps)

@[simp] private theorem update_raw (raw rev code next : List Bool) :
    Function.update (memory raw rev code) .raw next = memory next rev code := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_reversed (raw rev code next : List Bool) :
    Function.update (memory raw rev code) .reversed next = memory raw next code := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_code (raw rev code next : List Bool) :
    Function.update (memory raw rev code) .code next = memory raw rev next := by
  funext k
  cases k <;> rfl

private theorem step_tag_true (raw rev code : List Bool) :
    step (live .tag (true :: raw) rev code) = some (live .bit raw rev code) := by
  simp [live, program, pop, jump, memory]

private theorem step_tag_false (raw rev code : List Bool) :
    step (live .tag (false :: raw) rev code) = some (live .restore raw rev code) := by
  simp [live, program, pop, jump, memory]

private theorem step_payload (x : Bool) (raw rev code : List Bool) :
    step (live .bit (x :: raw) rev code) = some (live .tag raw (x :: rev) code) := by
  simp [live, program, pop, jump, pushBit, memory]

private theorem step_restore (x : Bool) (raw rev code : List Bool) :
    step (live .restore raw (x :: rev) code) = some (live .restore raw rev (x :: code)) := by
  simp [live, program, pop, jump, pushBit, memory]

private theorem step_finished (raw code : List Bool) :
    step (live .restore raw [] code) = some (ready code raw) := by
  simp [live, ready, program, pop, succeed, memory]

private theorem step_tag_missing (rev out : List Bool) :
    step (live .tag [] rev out) = some (rejected rev out) := by
  simp [live, rejected, program, pop, reject, memory]

private theorem step_payload_missing (rev out : List Bool) :
    step (live .bit [] rev out) = some (rejected rev out) := by
  simp [live, rejected, program, pop, reject, memory]

/-- No false tag appears before the word ends or a tag lacks its payload. -/
inductive Malformed : List Bool → Prop
  | missing : Malformed []
  | truncated : Malformed [true]
  | field (x : Bool) {tail : List Bool} : Malformed tail → Malformed (true :: x :: tail)

theorem input_cases : ∀ input : List Bool,
    (∃ code raw, input = frame code ++ raw) ∨ Malformed input
  | [] => Or.inr Malformed.missing
  | false :: tail => Or.inl ⟨[], tail, rfl⟩
  | [true] => Or.inr Malformed.truncated
  | true :: x :: tail => by
    rcases input_cases tail with ⟨code,raw,rfl⟩ | malformed
    · exact Or.inl ⟨x :: code, raw, rfl⟩
    · exact Or.inr (Malformed.field x malformed)

/-- On a malformed frame the pass rejects after scanning the whole supplied
word and attempting one further read. -/
theorem reject_frame {input : List Bool} (bad : Malformed input) (rev out : List Bool) :
    ∃ finalBuffer, Steps step (input.length + 1) (live .tag input rev out) (rejected finalBuffer out) := by
  induction bad generalizing rev with
  | missing => exact ⟨rev, Steps.one (step_tag_missing rev out)⟩
  | truncated =>
    exact ⟨rev, (Steps.one (step_tag_true [] rev out)).trans
      (Steps.one (step_payload_missing rev out))⟩
  | @field bit tail bad previous =>
    obtain ⟨final, tailRun⟩ := previous (bit :: rev)
    have first := Steps.one (step_tag_true (bit :: tail) rev out)
    have next := Steps.one (step_payload bit tail rev out)
    refine ⟨final, ?_⟩
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (first.trans next).trans tailRun

/-- Exactly one step per frame bit, including the terminating false.
No step of this phase consumes a symbol of the raw suffix. -/
theorem read_frame (code raw rev out : List Bool) :
    Steps step (2 * code.length + 1) (live .tag (frame code ++ raw) rev out)
      (live .restore raw (code.reverse ++ rev) out) := by
  induction code generalizing rev with
  | nil => simpa using Steps.one (step_tag_false raw rev out)
  | cons x code previous =>
    have first := Steps.one (step_tag_true (x :: (frame code ++ raw)) rev out)
    have next := Steps.one (step_payload x (frame code ++ raw) rev out)
    have rest := previous (x :: rev)
    have duration : (1 + 1) + (2 * code.length + 1) = 2 * (x :: code).length + 1 := by
      simp only [List.length_cons]
      omega
    simpa only [frame_cons, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, duration] using (first.trans next).trans rest

theorem restore_code (raw reversed out : List Bool) :
    Steps step (reversed.length + 1) (live .restore raw reversed out)
      (ready (reversed.reverse ++ out) raw) := by
  induction reversed generalizing out with
  | nil => simpa using Steps.one (step_finished raw out)
  | cons x reversed previous =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_assoc, Nat.add_comm] using
        (Steps.one (step_restore x raw reversed out)).trans (previous (x :: out))

theorem initial (input : List Bool) : initList machine input = live .tag input [] [] := by
  unfold initList live
  congr 1
  funext k
  cases k <;> rfl

/-- The exact successful run, including code restoration, takes `3|code|+2`
steps regardless of the suffix length. The suffix stays in its original
input stack and the decoded code is in the distinct code stack. -/
theorem split_runs (code raw : List Bool) :
    Steps machine.step (3 * code.length + 2) (initList machine (frame code ++ raw)) (ready code raw) := by
  rw [initial]
  change Steps step (3 * code.length + 2) (live .tag (frame code ++ raw) [] []) (ready code raw)
  have parsed := read_frame code raw [] []
  simp only [List.append_nil] at parsed
  have restored := restore_code raw code.reverse []
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at restored
  have duration : (2 * code.length + 1) + (code.length + 1) = 3 * code.length + 2 := by omega
  simpa only [duration] using parsed.trans restored

theorem ready_stacks (code raw : List Bool) :
    (ready code raw).stk .code = code ∧ (ready code raw).stk .raw = raw ∧
      (ready code raw).stk .reversed = [] ∧ (ready code raw).var = some true ∧
      machine.step (ready code raw) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end PvsNP.TM2SelfFrameSplit

theorem solution (code raw : List Bool) :
    (fun state : Option Config => state.bind machine.step)^[3*code.length+2]
      (some (initList machine (frame code ++ raw))) = some (ready code raw) ∧
    (ready code raw).stk .code = code ∧
    (ready code raw).stk .raw = raw ∧
    (ready code raw).stk .reversed = [] ∧
    (ready code raw).var = some true ∧
    machine.step (ready code raw) = none
  := ⟨PvsNP.TM2SelfFrameSplit.split_runs code raw, PvsNP.TM2SelfFrameSplit.ready_stacks code raw⟩

#print axioms solution
