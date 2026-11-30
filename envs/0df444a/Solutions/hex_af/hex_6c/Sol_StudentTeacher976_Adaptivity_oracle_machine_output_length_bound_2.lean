-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.oracle_machine_output_length_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:10:11.111315+00:00
-- url     : https://prove2.me/submissions/349c90d0-3ef3-4002-b964-fbfd69e27cdc

import Theorems.hex_b1.hex_8b.Thm_StudentTeacher976_Adaptivity_oracle_run_head_and_space_envelope
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.ActualQueryClockLength
open QAdvFew.PoQOracle

theorem step_upper (M : OTM) (O : Oracle) (c : M.Cfg) (t : ℕ)
    (hq : c.qh ≤ (t : ℤ)) (hh : c.qhi ≤ (t : ℤ)) :
    (M.step O c).qh ≤ ((t+1 : ℕ) : ℤ) ∧
      (M.step O c).qhi ≤ ((t+1 : ℕ) : ℤ) := by
  unfold OTM.step
  split
  · try dsimp only
    omega
  · split
    · try dsimp only
      omega
    · try dsimp only
      have hm := (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.2.2.isLt
      omega

theorem run_upper (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    (M.runCfg O x t).qh ≤ (t : ℤ) ∧ (M.runCfg O x t).qhi ≤ (t : ℤ) := by
  induction t with
  | zero => simp [OTM.runCfg,OTM.init]
  | succ t ih =>
    rw [OTM.runCfg,Function.iterate_succ_apply']
    exact step_upper M O _ t ih.1 ih.2

theorem takeWhile_length_le {α : Type} (f : α → Bool) (l : List α) :
    (l.takeWhile f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : f a <;> simp_all

theorem readBits_length {g : ℕ} (tape : ℤ → Fin (g+3)) (hi : ℤ) :
    (OTM.readBits tape hi).length ≤ (hi+1).toNat := by
  unfold OTM.readBits
  calc
    _ ≤ (((List.range (hi+1).toNat).map fun j => OTM.bitOf (tape j)).takeWhile (·.isSome)).length :=
      List.reduceOption_length_le _
    _ ≤ ((List.range (hi+1).toNat).map fun j => OTM.bitOf (tape j)).length := takeWhile_length_le _ _
    _ = (hi+1).toNat := by simp

theorem query_length (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi).length ≤ t+1 := by
  have hu := (run_upper M O x t).2
  exact (readBits_length _ _).trans (by omega)

theorem query_length_before_clock (M : OTM) (O : Oracle) (x : Word)
    (p : Polynomial ℕ) (t : ℕ) (ht : t < p.eval x.length) :
    (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi).length ≤ p.eval x.length :=
  (query_length M O x t).trans (by omega)

end StudentTeacher976.Adaptivity.ActualQueryClockLength
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (M : OTM) (O : Oracle) (x : List Bool) (t : ℕ) :
    (M.output O x t).length ≤ x.length + t + 1 := by
  obtain ⟨hwL,hwU,hlL,hhi,hqL,hqU,hqlL,hquU,hspace⟩ :=
    oracle_run_head_and_space_envelope M O x t
  have hr := ActualQueryClockLength.readBits_length (M.runCfg O x t).work (M.runCfg O x t).whi
  unfold OTM.output
  exact hr.trans (by omega)
end
