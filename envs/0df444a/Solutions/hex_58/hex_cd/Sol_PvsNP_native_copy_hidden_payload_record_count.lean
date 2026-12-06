-- Prove2me | solution 1 for PvsNP.native_copy_hidden_payload_record_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:07:28.513685+00:00
-- url     : https://prove2.me/submissions/af85e1c1-cdd4-4758-8e9b-c0fbe95e2c7d

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

namespace PvsNP.PhaseCopyInformation

open Turing.MultiTapeTM.Universal

def bitSymbol (b : Bool) : Option ℕ := if b then some 1 else some 0

def copyAction (b : Bool) : Act :=
  ⟨.zero, [(none, .pos), (some (bitSymbol b), .pos)], none, some 0⟩

def copyMachine : Desc := ⟨2, 0, [
  (⟨0, none, [some 0, none]⟩, copyAction false),
  (⟨0, none, [some 1, none]⟩, copyAction true)]⟩

/-- Both heads are at position p. Seen symbols are nearest-first in
the left lists, while the destination from the head onward is blank. -/
def config (p : ℤ) (seen todo : List Bool) : SCfg :=
  ⟨some 0, 1, [
    ⟨p, seen.map bitSymbol, todo.map bitSymbol⟩,
    ⟨p, seen.map bitSymbol, []⟩]⟩

def advance (c : SCfg) : SCfg := (stepWith copyMachine c none).1

theorem copy_tick (p : ℤ) (seen todo : List Bool) (b : Bool) :
    stepWith copyMachine (config p seen (b :: todo)) none =
      (config (p + 1) (b :: seen) todo, none) := by
  cases b <;> rfl

theorem copy_prefix (front suffix seen : List Bool) (start : ℤ) :
    (advance^[front.length]) (config start seen (front ++ suffix)) =
      config (start + (front.length : ℤ)) (front.reverse ++ seen) suffix := by
  induction front generalizing seen start with
  | nil => simp
  | cons bit rest ih =>
      simp only [List.length_cons, Function.iterate_succ_apply, List.cons_append]
      rw [show advance (config start seen (bit :: (rest ++ suffix))) =
        config (start + 1) (bit :: seen) (rest ++ suffix) from
          congrArg Prod.fst (copy_tick start seen (rest ++ suffix) bit)]
      rw [ih]
      congr 1
      · omega
      · simp [List.reverse_cons, List.append_assoc]

def coarse (c : SCfg) : SCfg :=
  ⟨c.state, c.inputPos, c.workTapes.map (fun t =>
    ⟨t.head, t.left.map (Option.map (fun _ => 0)), t.right.map (Option.map (fun _ => 0))⟩)⟩

theorem coarse_bits (bits : List Bool) :
    (bits.map bitSymbol).map (Option.map (fun _ => 0)) =
      List.replicate bits.length (some 0) := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
      cases b <;> simp [bitSymbol, ih, List.replicate_succ]

theorem coarse_config (p : ℤ) (s₁ s₂ t₁ t₂ : List Bool)
    (seen : s₁.length = s₂.length) (todo : t₁.length = t₂.length) :
    coarse (config p s₁ t₁) = coarse (config p s₂ t₂) := by
  simp only [coarse, config, List.map_cons, List.map_nil, coarse_bits, seen, todo]

theorem time_copy (bits : List Bool) (time : ℕ) (fits : time ≤ bits.length) :
    (advance^[time]) (config 0 [] bits) =
      config (time : ℤ) (bits.take time).reverse (bits.drop time) := by
  have prefixLength : (bits.take time).length = time := by
    simp [List.length_take, Nat.min_eq_left fits]
  have eq := copy_prefix (bits.take time) (bits.drop time) [] 0
  rw [prefixLength, List.take_append_drop] at eq
  simpa only [zero_add, List.append_nil] using eq

/-- All fine words of the same length have the same projected history
at every tick through completion of the silent copy. -/
theorem histories_agree (left right : List Bool) (len : left.length = right.length)
    (time : ℕ) (fits : time ≤ left.length) :
    coarse ((advance^[time]) (config 0 [] left)) =
      coarse ((advance^[time]) (config 0 [] right)) := by
  rw [time_copy left time fits, time_copy right time (by omega)]
  apply coarse_config
  · simp [List.length_take, len]
  · simp [len]

def fineTarget (bits : List Bool) : List (Option ℕ) :=
  (((advance^[bits.length]) (config 0 [] bits)).workTapes[1]?).elim [] Tape.left

theorem fineTarget_exact (bits : List Bool) :
    fineTarget bits = bits.reverse.map bitSymbol := by
  unfold fineTarget
  rw [time_copy bits bits.length le_rfl]
  simp [config]

theorem bitSymbol_injective : Function.Injective bitSymbol := by
  intro b c equal
  cases b <;> cases c <;> simp_all [bitSymbol]

/-- Any record which reconstructs the exact hidden destination tape on
this single projected history has at least one value per Boolean word. -/
theorem copy_fiber_record_count {Record : Type*} [Fintype Record] (n : ℕ)
    (encode : (Fin n → Bool) → Record) (decode : Record → List (Option ℕ))
    (correct : ∀ bits, decode (encode bits) = fineTarget (List.ofFn bits)) :
    2 ^ n ≤ Fintype.card Record := by
  have injective : Function.Injective encode := by
    intro a b equal
    have payload := (correct a).symm.trans ((congrArg decode equal).trans (correct b))
    rw [fineTarget_exact, fineTarget_exact] at payload
    have sameRev := (List.map_injective_iff.mpr bitSymbol_injective) payload
    have same := congrArg List.reverse sameRev
    simpa using same
  simpa using Fintype.card_le_of_injective encode injective

end PvsNP.PhaseCopyInformation

theorem solution {Record : Type} [Fintype Record] (n : ℕ) (encode : (Fin n → Bool) → Record)
    (decode : Record → List (Option ℕ)) :
    let symbol := fun b : Bool => if b then some (1 : ℕ) else some 0
    let action := fun b : Bool =>
      (⟨.zero, [(none, .pos), (some (symbol b), .pos)], none, some 0⟩ :
        Turing.MultiTapeTM.Universal.Act)
    let d : Turing.MultiTapeTM.Universal.Desc := ⟨2, 0, [
      (⟨0, none, [some 0, none]⟩, action false),
      (⟨0, none, [some 1, none]⟩, action true)]⟩
    let start := fun bits : List Bool =>
      (⟨some 0, 1, [⟨0, [], bits.map symbol⟩, ⟨0, [], []⟩]⟩ :
        Turing.MultiTapeTM.Universal.SCfg)
    let run := fun (time : ℕ) (bits : List Bool) =>
      (fun c => (Turing.MultiTapeTM.Universal.stepWith d c none).1)^[time] (start bits)
    let coarse := fun c : Turing.MultiTapeTM.Universal.SCfg =>
      (⟨c.state, c.inputPos, c.workTapes.map (fun t =>
        ⟨t.head, t.left.map (Option.map (fun _ => 0)), t.right.map (Option.map (fun _ => 0))⟩)⟩ :
          Turing.MultiTapeTM.Universal.SCfg)
    (∀ (x y : Fin n → Bool) t, t ≤ n →
      coarse (run t (List.ofFn x)) = coarse (run t (List.ofFn y))) ∧
    ((∀ x, decode (encode x) = ((run n (List.ofFn x)).workTapes[1]?).elim []
        Turing.MultiTapeTM.Universal.Tape.left) → 2 ^ n ≤ Fintype.card Record) := by
  refine ⟨?_, ?_⟩
  · intro x y t ht
    exact PvsNP.PhaseCopyInformation.histories_agree (List.ofFn x) (List.ofFn y)
      (by simp) t (by simpa using ht)
  · intro correct
    apply PvsNP.PhaseCopyInformation.copy_fiber_record_count n encode decode
    intro x
    have given := correct x
    change decode (encode x) =
      ((PvsNP.PhaseCopyInformation.advance^[n])
        (PvsNP.PhaseCopyInformation.config 0 [] (List.ofFn x))).workTapes[1]?.elim []
        Turing.MultiTapeTM.Universal.Tape.left at given
    simpa only [PvsNP.PhaseCopyInformation.fineTarget, List.length_ofFn] using given
