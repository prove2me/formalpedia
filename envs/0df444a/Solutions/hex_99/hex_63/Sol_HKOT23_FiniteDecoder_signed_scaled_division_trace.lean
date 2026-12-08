-- Prove2me | solution 1 for HKOT23.FiniteDecoder.signed_scaled_division_trace
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:28:12.467305+00:00
-- url     : https://prove2.me/submissions/d1bc8388-e5b2-4d58-bf67-d5e1f619f039

import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic

set_option autoImplicit false
set_option linter.all false

open Section5Verified.HermiteArithmetic

private def roundedDivisionCode (r a scale denominator : ℕ) : List Instruction :=
  [⟨.neg a,r⟩,⟨.select a r a,r+1⟩,⟨.mul scale (r+1),r+2⟩,
    ⟨.div (r+2) denominator,r+3⟩,⟨.neg (r+3),r+4⟩,
    ⟨.select a (r+4) (r+3),r+5⟩]

theorem solution (r a scale denominator w : ℕ) (ha : a < r) (hs : scale < r) (hd : denominator < r) :
    ∃ code : List Instruction, code.length = 6 ∧
      ∀ u : ℕ → ℤ, 0 < u denominator → 2*(u denominator).natAbs ≤ 2^w →
        (u scale).natAbs*(u a).natAbs+1 < 2^w →
        safe w u code ∧ (∀ j < r, run u code j = u j) ∧
        run u code (r+5) =
          if u a < 0 then -((u scale)*(-u a) / (u denominator))
          else (u scale)*(u a) / (u denominator) := by
  refine ⟨roundedDivisionCode r a scale denominator,rfl,?_⟩
  intro u hdpos hden hscale
  have H : (if u a < 0 then -u a else u a).natAbs = (u a).natAbs := by
    split <;> simp
  refine ⟨?_,?_,?_⟩
  · simp only [roundedDivisionCode,safe,Instruction.step,Operation.fits,Operation.eval]
    simp (disch := omega) only [Function.update_self,Function.update_of_ne,Int.natAbs_mul,H,true_and,and_true]
    exact ⟨by omega,hdpos,hden,hscale⟩
  · intro j hj
    simp (disch := omega) only [roundedDivisionCode,run,List.foldl_cons,List.foldl_nil,
      Instruction.step,Function.update_of_ne]
  · simp (disch := omega) only [roundedDivisionCode,run,List.foldl_cons,List.foldl_nil,
      Instruction.step,Operation.eval,Function.update_self,Function.update_of_ne]
    split <;> simp_all
