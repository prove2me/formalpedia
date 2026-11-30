-- Prove2me | solution 1 for AMRangeAvoid.Characterization.Aux.polyTime_outlen
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:48:30.186047+00:00
-- url     : https://prove2.me/submissions/3396166b-2726-4376-b096-06f5ab491cf0

import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

set_option autoImplicit true

open Turing

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin

namespace Turing

namespace TM2

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}

/-- The number of `push` statements executed inside a single statement chain.

A single `TM2.step` runs a whole chain (`push`/`peek`/`pop`/`load`/`branch` continue within the
same step), ending at `goto` or `halt`; `amr_pushes` therefore bounds the number of symbols that a step
can add to the stacks. -/
def amr_pushes : Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + amr_pushes q
  | .peek _ _ q => amr_pushes q
  | .pop _ _ q => amr_pushes q
  | .load _ q => amr_pushes q
  | .branch _ q r => max (amr_pushes q) (amr_pushes r)
  | .goto _ => 0
  | .halt => 0

variable [Fintype K] [DecidableEq K]

/-- Total number of symbols stored on all stacks. -/
def amr_volume (s : (k : K) → List (Γ k)) : ℕ := ∑ k, (s k).length

theorem amr_length_update (s : (k : K) → List (Γ k)) (k : K) (v : List (Γ k)) :
    (fun j => (Function.update s k v j).length) =
      Function.update (fun j => (s j).length) k v.length := by
  funext j
  by_cases h : j = k
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem amr_volume_update (s : (k : K) → List (Γ k)) (k : K) (v : List (Γ k)) :
    amr_volume (Function.update s k v) + (s k).length = amr_volume s + v.length := by
  classical
  unfold amr_volume
  rw [amr_length_update, Finset.sum_update_of_mem (Finset.mem_univ k)]
  have hh := Finset.sum_erase_add (Finset.univ : Finset K) (fun j => (s j).length)
    (Finset.mem_univ k)
  rw [Finset.sdiff_singleton_eq_erase]
  omega

theorem amr_stepAux_volume (q : Stmt Γ Λ σ) (v : σ) (s : (k : K) → List (Γ k)) :
    amr_volume (TM2.stepAux q v s).stk ≤ amr_volume s + amr_pushes q := by
  induction q generalizing v s with
  | push k g q ih =>
      have hv := amr_volume_update s k (g v :: s k)
      simp only [List.length_cons] at hv
      have hq := ih v (Function.update s k (g v :: s k))
      simp only [TM2.stepAux, amr_pushes]
      omega
  | peek k g q ih => exact ih _ _
  | pop k g q ih =>
      have hv := amr_volume_update s k (s k).tail
      have hl := List.length_tail (l := s k)
      have hq := ih (g v (s k).head?) (Function.update s k (s k).tail)
      simp only [TM2.stepAux, amr_pushes]
      omega
  | load g q ih => exact ih _ _
  | branch g q r ihq ihr =>
      cases hg : g v
      · simp only [TM2.stepAux, hg, Bool.cond_false, amr_pushes]
        exact (ihr v s).trans (Nat.add_le_add_left (le_max_right (amr_pushes q) _) _)
      · simp only [TM2.stepAux, hg, Bool.cond_true, amr_pushes]
        exact (ihq v s).trans (Nat.add_le_add_left (le_max_left _ (amr_pushes r)) _)
  | goto g => simp only [TM2.stepAux, amr_pushes, Nat.add_zero]; exact le_refl _
  | halt => simp only [TM2.stepAux, amr_pushes, Nat.add_zero]; exact le_refl _

end TM2

open TM2 in
/-- Number of symbols a machine can add to all of its stacks in one step, summed over its program. -/
noncomputable def FinTM2.amr_growth (tm : FinTM2) : ℕ := ∑ l, TM2.amr_pushes (tm.m l)

namespace FinTM2

variable (tm : FinTM2)

theorem amr_flip_bind_none : (flip bind tm.step) (none : Option tm.Cfg) = none := rfl

theorem amr_flip_bind_some (c : tm.Cfg) : (flip bind tm.step) (some c) = tm.step c := rfl

theorem amr_step_volume {a b : tm.Cfg} (h : tm.step a = some b) :
    TM2.amr_volume b.stk ≤ TM2.amr_volume a.stk + tm.amr_growth := by
  classical
  obtain ⟨l, v, s⟩ := a
  cases l with
  | none => exact absurd h (by simp [FinTM2.step, TM2.step])
  | some l =>
      have hb : b = TM2.stepAux (tm.m l) v s := (Option.some.inj h).symm
      rw [hb, FinTM2.amr_growth]
      refine (TM2.amr_stepAux_volume _ _ _).trans (Nat.add_le_add_left ?_ _)
      exact Finset.single_le_sum (f := fun x => TM2.amr_pushes (tm.m x))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)

theorem amr_iterate_volume (tm : FinTM2) : ∀ (m : ℕ) (a b : tm.Cfg),
    (flip bind tm.step)^[m] (some a) = some b →
      TM2.amr_volume b.stk ≤ TM2.amr_volume a.stk + m * tm.amr_growth
  | 0, a, b, h => by
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
      subst h; simp
  | m + 1, a, b, h => by
      rw [Function.iterate_succ_apply'] at h
      cases hprev : (flip bind tm.step)^[m] (some a) with
      | none => rw [hprev, tm.amr_flip_bind_none] at h; exact absurd h (by simp)
      | some c =>
          rw [hprev, tm.amr_flip_bind_some] at h
          have ih := amr_iterate_volume tm m a c hprev
          have hs := tm.amr_step_volume h
          have hmul : (m + 1) * tm.amr_growth = m * tm.amr_growth + tm.amr_growth := Nat.succ_mul _ _
          rw [hmul]
          omega

theorem amr_volume_initList (s : List (tm.Γ tm.k₀)) : TM2.amr_volume (initList tm s).stk = s.length := by
  classical
  unfold TM2.amr_volume
  rw [Finset.sum_eq_single tm.k₀]
  · simp [initList]
  · intro k _ hk
    simp only [initList, dif_neg hk, List.length_nil]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem amr_volume_haltList (s : List (tm.Γ tm.k₁)) : TM2.amr_volume (haltList tm s).stk = s.length := by
  classical
  unfold TM2.amr_volume
  rw [Finset.sum_eq_single tm.k₁]
  · simp [haltList]
  · intro k _ hk
    simp only [haltList, dif_neg hk, List.length_nil]
  · intro h; exact absurd (Finset.mem_univ _) h

end FinTM2

end Turing

namespace StateTransition

variable {α : Type*}

/-- A step bound may always be weakened. -/
def EvalsToInTime.amr_mono {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hm : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hm⟩

end StateTransition

namespace Turing

/-- **Output length bound for an arbitrary `FinTM2`.** If `tm` outputs `t` on input `s` within `n`
steps, then `t` has at most `s.length + n * amr_growth` symbols. -/
theorem TM2OutputsInTime.amr_output_length_le {tm : FinTM2} {s : List (tm.Γ tm.k₀)}
    {t : List (tm.Γ tm.k₁)} {n : ℕ}
    (h : TM2OutputsInTime tm s (some t) n) : t.length ≤ s.length + n * tm.amr_growth := by
  have hvol := tm.amr_iterate_volume h.steps (initList tm s) (haltList tm t) h.evals_in_steps
  rw [tm.amr_volume_initList, tm.amr_volume_haltList] at hvol
  exact hvol.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

end Turing



open AMRangeAvoid.Characterization in
theorem solution {f : Bits → Bits} (hf : PolyTime f) :
    ∃ q : Polynomial ℕ, ∀ b, (f b).length ≤ q.eval b.length := by
  obtain ⟨h⟩ := hf
  refine ⟨Polynomial.X + h.time * Polynomial.C h.tm.amr_growth, fun b => ?_⟩
  have := Turing.TM2OutputsInTime.amr_output_length_le (h.outputsFun b)
  simp only [List.length_map] at this
  simpa using this
