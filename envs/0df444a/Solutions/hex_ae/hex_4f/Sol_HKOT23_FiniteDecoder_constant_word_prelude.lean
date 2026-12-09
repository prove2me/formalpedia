-- Prove2me | solution 1 for HKOT23.FiniteDecoder.constant_word_prelude
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:12:51.926114+00:00
-- url     : https://prove2.me/submissions/edab5f56-a752-4921-bb90-ca219e384949

import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic

set_option autoImplicit false
set_option linter.all false

open Section5Verified.HermiteArithmetic

private def schedule (r : ℕ) : List ℤ → List Instruction
  | [] => []
  | a::l => ⟨.constant a,r⟩ :: schedule (r+1) l

private theorem schedule_length (r : ℕ) (l : List ℤ) : (schedule r l).length = l.length := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simp [schedule,ih]

private theorem schedule_correct (r w : ℕ) (l : List ℤ) (u : ℕ → ℤ)
    (h : ∀ a ∈ l, a.natAbs < 2^w) :
    safe w u (schedule r l) ∧ (∀ i < r, run u (schedule r l) i = u i) ∧
      ∀ i : Fin l.length, run u (schedule r l) (r+i) = l[i] := by
  induction l generalizing r u with
  | nil =>
    simp [schedule,safe,run]
  | cons a l ih =>
    let v := Function.update u r a
    obtain ⟨hs,hp,ho⟩ := ih (r+1) v (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨⟨h a (by simp),hs⟩,?_,?_⟩
    · intro i hi
      change run v (schedule (r+1) l) i = u i
      rw [hp i (by omega)]
      exact Function.update_of_ne (by omega) _ _
    · intro i
      change run v (schedule (r+1) l) (r+i) = (a::l)[i]
      refine Fin.cases ?_ (fun j => ?_) i
      · change run v (schedule (r+1) l) r = a
        rw [hp r (by omega)]
        simp [v]
      · change run v (schedule (r+1) l) (r+(j.val+1)) = l[j]
        rw [show r+(j.val+1) = r+1+j.val by omega]
        exact ho j

theorem solution (r w n : ℕ) (c : Fin n → ℤ) (h : ∀ i, (c i).natAbs < 2^w) :
    ∃ code : List Instruction, code.length = n ∧
      ∀ u : ℕ → ℤ, safe w u code ∧ (∀ i<r, run u code i = u i) ∧
        ∀ i : Fin n, run u code (r+i) = c i := by
  let l := List.ofFn c
  have H : l.length = n := by simp [l]
  refine ⟨schedule r l,(schedule_length _ _).trans H,?_⟩
  intro u
  obtain ⟨a,b,d⟩ := schedule_correct r w l u (fun x hx => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h i)
  refine ⟨a,b,?_⟩
  intro i
  simpa [l] using d (i.cast H.symm)
