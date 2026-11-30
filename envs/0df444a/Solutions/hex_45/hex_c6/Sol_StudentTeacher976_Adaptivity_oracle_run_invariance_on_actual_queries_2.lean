-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.oracle_run_invariance_on_actual_queries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:38:28.566321+00:00
-- url     : https://prove2.me/submissions/56fbf28d-b7b6-46f2-8310-126791f3eb62

import Theorems.hex_43.hex_b0.Thm_StudentTeacher976_Adaptivity_oracle_first_divergence_is_a_query

set_option autoImplicit false

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (M : OTM) (O J : Oracle) (x : Word) (T : ℕ)
    (hqueries : ∀ t, t < T →
      let c := M.runCfg O x t;
      c.state = 3 → J (OTM.readBits c.query c.qhi) = O (OTM.readBits c.query c.qhi)) :
    ∀ t, t ≤ T →
      M.runCfg J x t = M.runCfg O x t ∧
      M.result J x t = M.result O x t ∧
      M.output J x t = M.output O x t ∧
      M.space J x t = M.space O x t := by
  intro t ht
  have hcfg : M.runCfg J x t = M.runCfg O x t := by
    by_contra hn
    obtain ⟨s,hs,hbefore,hstate,hanswer,hwidth,hnext⟩ :=
      oracle_first_divergence_is_a_query M O J x t hn
    exact hanswer (hqueries s (lt_of_lt_of_le hs ht) hstate)
  exact ⟨hcfg,by simp only [OTM.result,hcfg],by simp only [OTM.output,hcfg],
    by simp only [OTM.space,hcfg]⟩
end
