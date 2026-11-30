-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.oracle_run_invariance_on_actual_queries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:34:48.892838+00:00
-- url     : https://prove2.me/submissions/b9bdeb65-85fc-43c6-a8f8-ff098611a259

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleQueryCoupling
open QAdvFew.PoQOracle

private theorem one_step (M : OTM) (O J : Oracle) (c : M.Cfg)
    (h : c.state = 3 → J (OTM.readBits c.query c.qhi) = O (OTM.readBits c.query c.qhi)) :
    M.step J c = M.step O c := by
  by_cases hh : c.state = 1 ∨ c.state = 2
  · simp only [OTM.step,if_pos hh]
  · by_cases hq : c.state = 3
    · simp only [OTM.step,if_neg hh,if_pos hq,h hq]
    · simp only [OTM.step,if_neg hh,if_neg hq]

theorem invariance (M : OTM) (O J : Oracle) (x : Word) (T : ℕ)
    (hqueries : ∀ t, t < T →
      let c := M.runCfg O x t;
      c.state = 3 → J (OTM.readBits c.query c.qhi) = O (OTM.readBits c.query c.qhi)) :
    ∀ t, t ≤ T →
      M.runCfg J x t = M.runCfg O x t ∧
      M.result J x t = M.result O x t ∧
      M.output J x t = M.output O x t ∧
      M.space J x t = M.space O x t := by
  have hcfg : ∀ t, t ≤ T → M.runCfg J x t = M.runCfg O x t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [OTM.runCfg,Function.iterate_succ_apply']
      change M.step J (M.runCfg J x t) = M.step O (M.runCfg O x t)
      rw [ih (by omega)]
      exact one_step M O J _ (hqueries t (by omega))
  intro t ht
  have hc := hcfg t ht
  exact ⟨hc,by simp only [OTM.result,hc],by simp only [OTM.output,hc],
    by simp only [OTM.space,hc]⟩
end StudentTeacher976.Adaptivity.OracleQueryCoupling
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (M : OTM) (O J : Oracle) (x : Word) (T : ℕ)
    (hqueries : ∀ t, t < T →
      let c := M.runCfg O x t;
      c.state = 3 → J (OTM.readBits c.query c.qhi) = O (OTM.readBits c.query c.qhi)) :
    ∀ t, t ≤ T →
      M.runCfg J x t = M.runCfg O x t ∧
      M.result J x t = M.result O x t ∧
      M.output J x t = M.output O x t ∧
      M.space J x t = M.space O x t := OracleQueryCoupling.invariance M O J x T hqueries
end
