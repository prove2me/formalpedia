-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_word_output_polynomial_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:43:32.525132+00:00
-- url     : https://prove2.me/submissions/0f4d8c4d-0ccd-4e7c-af3d-ca3c03474bc6

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity

set_option autoImplicit false

section

set_option autoImplicit false

namespace QAdvFew.PoQOracle.OTM

theorem step_work_upper (M : OTM) (O : Oracle) (c : M.Cfg) (b : ℤ)
    (hh : c.wh ≤ b) (hu : c.whi ≤ b) :
    (M.step O c).wh ≤ b + 1 ∧ (M.step O c).whi ≤ b + 1 := by
  unfold step
  split
  · exact ⟨by omega, by omega⟩
  · split
    · exact ⟨by dsimp; omega, by dsimp; omega⟩
    · have hm : ((M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.1.val : ℤ) ≤ 2 := by
        exact_mod_cast (Nat.le_of_lt_succ
          (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.1.isLt)
      constructor
      · dsimp
        omega
      · dsimp
        exact max_le (by omega) (by omega)

theorem run_work_upper (M : OTM) (O : Oracle) (x : List Bool) (t : ℕ) :
    (M.runCfg O x t).wh ≤ (x.length : ℤ) + t ∧
      (M.runCfg O x t).whi ≤ (x.length : ℤ) + t := by
  induction t with
  | zero => simp [runCfg, init]
  | succ t ih =>
    have hs := step_work_upper M O (M.runCfg O x t) ((x.length : ℤ) + t) ih.1 ih.2
    simpa [runCfg, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one,
      add_assoc] using hs

theorem readBits_length_upper {g : ℕ} (tape : ℤ → Fin (g + 3)) (hi : ℤ) :
    (readBits tape hi).length ≤ (hi + 1).toNat := by
  unfold readBits
  calc
    _ ≤ (((List.range (hi + 1).toNat).map (fun i => bitOf (tape i))).takeWhile
        (·.isSome)).length := List.reduceOption_length_le _
    _ ≤ ((List.range (hi + 1).toNat).map (fun i => bitOf (tape i))).length :=
      (List.takeWhile_sublist _).length_le
    _ = _ := by simp

/-- No oracle answer writes on the work tape; each ordinary transition moves
the head by at most one. Output length is therefore bounded by input plus time. -/
theorem output_length_upper (M : OTM) (O : Oracle) (x : List Bool) (t : ℕ) :
    (M.output O x t).length ≤ x.length + t + 1 := by
  have hread := readBits_length_upper (M.runCfg O x t).work (M.runCfg O x t).whi
  have hupper := (run_work_upper M O x t).2
  unfold output
  apply hread.trans
  omega

end QAdvFew.PoQOracle.OTM

namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle

theorem InFP.polynomial_output_bound {i : ℕ} {F : Word → Word} (hF : InFP i F) :
    ∃ B : Polynomial ℕ, ∀ x, (F x).length ≤ B.eval x.length := by
  obtain ⟨O, M, clock, hO, hclock⟩ := hF
  refine ⟨Polynomial.X + clock + 1, ?_⟩
  intro x
  rw [← (hclock x).2]
  simpa using M.output_length_upper O x (clock.eval x.length)

end StudentTeacher976.Adaptivity
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {F : Word → Word} (hF : InFP i F) :
    ∃ B : Polynomial ℕ, ∀ x, (F x).length ≤ B.eval x.length := InFP.polynomial_output_bound hF
end
