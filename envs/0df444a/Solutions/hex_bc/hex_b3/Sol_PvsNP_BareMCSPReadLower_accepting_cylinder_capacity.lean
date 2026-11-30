-- Prove2me | solution 1 for PvsNP.BareMCSPReadLower.accepting_cylinder_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T07:07:06.496928+00:00
-- url     : https://prove2.me/submissions/29a09bed-7c2c-4b3c-b9fb-33ef20ee7f01

import Definitions.hex_7a.hex_3a.Def_AnchoredOneWorkTapeRun

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace PvsNP.BareMCSPReadLower

open WorkBoundarySplice OnlineWindowIO

variable {Q A : Type} {M : OnlineMachine Q A}

/-- Continuations with the same observed head symbol may replace the entire
unconsumed suffix. The complete work configurations and elapsed ticks agree. -/
theorem OnlineRun.replay_suffix {a b : OnlineConfig Q A} {ticks : ℕ}
    (run : OnlineRun M a b ticks) :
    ∃ pre : List Bool, a.2 = pre ++ b.2 ∧ pre.length ≤ ticks ∧
      ∀ zs : List Bool, zs.head? = b.2.head? →
        OnlineRun M (a.1,pre ++ zs) (b.1,zs) ticks := by
  induction run with
  | refl a =>
    exact ⟨[],rfl,Nat.zero_le _,fun zs _ => .refl _⟩
  | @next a mid b ticks first rest ih =>
    obtain ⟨pre,split,len,replay⟩ := ih
    rcases a with ⟨a,raw⟩
    change (M a.state (a.tape a.head) raw.head?).map _ = some mid at first
    cases command : M a.state (a.tape a.head) raw.head? with
    | none => rw [command] at first; contradiction
    | some row =>
      rcases row with ⟨q,value,d,consume⟩
      rw [command,Option.map_some,Option.some.injEq] at first
      subst mid
      let next : Config Q A := ⟨q,d.shift a.head,write a.tape a.head value⟩
      change unreadAfter consume raw = pre ++ b.2 at split
      change ∀ zs : List Bool, zs.head? = b.2.head? →
        OnlineRun M (next,pre ++ zs) (b.1,zs) ticks at replay
      cases consume with
      | false =>
        change raw = pre ++ b.2 at split
        refine ⟨pre,split,len.trans (Nat.le_succ _),fun zs h => .next ?_ (replay zs h)⟩
        have readHead : (pre ++ zs).head? = raw.head? := by
          rw [split]
          cases pre <;> simp [h]
        simp [onlineStep,readHead,command,unreadAfter,next]
      | true =>
        change raw.tail = pre ++ b.2 at split
        cases raw with
        | nil =>
          have empties : pre = [] ∧ b.2 = [] := List.append_eq_nil_iff.mp split.symm
          obtain ⟨rfl,endNil⟩ := empties
          refine ⟨[],by simpa using endNil.symm,Nat.zero_le _,?_⟩
          intro zs h
          have zNil : zs = [] := List.head?_eq_none_iff.mp (by simpa [endNil] using h)
          subst zs
          apply OnlineRun.next ?_ (replay [] (by simp [endNil]))
          change M a.state (a.tape a.head) none = some (q,value,d,true) at command
          change (M a.state (a.tape a.head) none).map _ = some _
          rw [command]
          rfl
        | cons bit raw =>
          change raw = pre ++ b.2 at split
          refine ⟨bit :: pre,by simp [split],Nat.succ_le_succ len,?_⟩
          intro zs h
          apply OnlineRun.next ?_ (replay zs h)
          change M a.state (a.tape a.head) (some bit) = some (q,value,d,true) at command
          change (M a.state (a.tape a.head) (some bit)).map _ = some _
          rw [command]
          rfl

private theorem replay_stop {b : OnlineConfig Q A}
    (stop : onlineStep M b = none) {zs : List Bool} (h : zs.head? = b.2.head?) :
    onlineStep M (b.1,zs) = none := by
  change (M b.1.state (b.1.tape b.1.head) zs.head?).map _ = none
  rw [h]
  cases cmd : M b.1.state (b.1.tape b.1.head) b.2.head? with
  | none => rfl
  | some row =>
    unfold onlineStep at stop
    rw [cmd] at stop
    cases stop

/-- An accepting run can constrain only its consumed prefix and at most one
additional bit. If every accepted word of this length has a finite code, the
unobserved bits inject into that code space. -/
theorem accepting_cylinder_capacity {Code : Type} [Fintype Code]
    (decode : Code → List Bool) (start : Config Q A) (N : ℕ) (Accept : Q → Prop)
    (sound : ∀ (w : List Bool) (z : OnlineConfig Q A) (t : ℕ),
      w.length = N → OnlineRun M (start,w) z t → onlineStep M z = none →
      Accept z.1.state → ∃ code, decode code = w)
    (w : List Bool) (z : OnlineConfig Q A) (ticks : ℕ) (lengthEq : w.length = N)
    (run : OnlineRun M (start,w) z ticks) (stop : onlineStep M z = none)
    (yes : Accept z.1.state) :
    let consumed := N-z.2.length
    consumed ≤ ticks ∧ 2^(N-consumed-1) ≤ Fintype.card Code := by
  classical
  obtain ⟨pre,split,steps,replay⟩ := OnlineRun.replay_suffix run
  have total : N = pre.length+z.2.length := by
    simpa only [lengthEq,List.length_append] using congrArg List.length split
  have consumed : N-z.2.length = pre.length := by omega
  refine ⟨by rwa [consumed],?_⟩
  let free := z.2.length-1
  let newTail (g : Fin free → Bool) := z.2.take 1 ++ List.ofFn g
  have tailHead (g : Fin free → Bool) : (newTail g).head? = z.2.head? := by
    unfold newTail
    cases zRight : z.2 with
    | nil =>
      have empty : List.ofFn g = [] := List.length_eq_zero_iff.mp (by simp [free,zRight])
      simp [empty]
    | cons bit rest => simp
  have sameSize (g : Fin free → Bool) : (pre ++ newTail g).length = N := by
    have : min 1 z.2.length + free = z.2.length := by dsimp [free]; omega
    simpa only [newTail,List.length_append,List.length_take,List.length_ofFn] using
      (by omega : pre.length+(min 1 z.2.length+free) = N)
  have codes (g : Fin free → Bool) : ∃ code, decode code = pre ++ newTail g :=
    sound (pre ++ newTail g) (z.1,newTail g) ticks (sameSize g) (replay _ (tailHead g))
      (replay_stop stop (tailHead g)) yes
  let enc (g : Fin free → Bool) : Code := (codes g).choose
  have injective : Function.Injective enc := by
    intro u v h
    have equal : pre ++ newTail u = pre ++ newTail v := by
      rw [← (codes u).choose_spec, ← (codes v).choose_spec]
      exact congrArg decode h
    apply List.ofFn_injective
    exact List.append_cancel_left (List.append_cancel_left equal)
  have capacity := Fintype.card_le_of_injective enc injective
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at capacity
  have exponent : N-(N-z.2.length)-1 = free := by dsimp [free]; omega
  rwa [exponent]

end PvsNP.BareMCSPReadLower

open PvsNP.WorkBoundarySplice PvsNP.OnlineWindowIO

variable {Q A : Type} {M : OnlineMachine Q A} in
theorem solution {Code : Type} [Fintype Code]
    (decode : Code → List Bool) (start : Config Q A) (N : ℕ) (Accept : Q → Prop)
    (sound : ∀ (w : List Bool) (z : OnlineConfig Q A) (t : ℕ),
      w.length = N → OnlineRun M (start,w) z t → onlineStep M z = none →
      Accept z.1.state → ∃ code, decode code = w)
    (w : List Bool) (z : OnlineConfig Q A) (ticks : ℕ) (lengthEq : w.length = N)
    (run : OnlineRun M (start,w) z ticks) (stop : onlineStep M z = none)
    (yes : Accept z.1.state) :
    let consumed := N-z.2.length
    consumed ≤ ticks ∧ 2^(N-consumed-1) ≤ Fintype.card Code :=
  PvsNP.BareMCSPReadLower.accepting_cylinder_capacity decode start N Accept sound w z ticks
    lengthEq run stop yes

#print axioms solution
