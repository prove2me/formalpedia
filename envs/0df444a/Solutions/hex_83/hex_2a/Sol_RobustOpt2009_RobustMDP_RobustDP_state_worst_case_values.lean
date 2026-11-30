-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.state_worst_case_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:44.501668+00:00
-- url     : https://prove2.me/submissions/57075c8f-ff0b-4d4c-ae82-35f8451ad07c

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_65.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_policy_evaluation
import Theorems.hex_b7.hex_19.Thm_RobustOpt2009_RobustMDP_RobustDP_saddle_value

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (t : ℕ) (i : Fin n) :
    (∀ u : Robust.Control n m N,
      IsGreatest (Set.range fun P : Robust.Nature M =>
          Robust.costFrom M.toData u P.val t (Robust.pointMass i))
        (Robust.policyValue M u t i)) ∧
    IsGreatest (Set.range fun P : Robust.Nature M =>
        sInf (Set.range fun u : Robust.Control n m N =>
          Robust.costFrom M.toData u P.val t (Robust.pointMass i)))
      (Robust.robustValue M t i) := by
  have hq : ∀ j, 0 ≤ Robust.pointMass i j := by
    intro j; unfold Robust.pointMass; split_ifs <;> norm_num
  have hs : ∀ v : Fin n → ℝ, ∑ j, Robust.pointMass i j * v j = v i := by
    intro v; simp [Robust.pointMass]
  constructor
  · intro u
    have h := RobustDP.policy_evaluation M u t (Robust.pointMass i) hq
    rwa [hs] at h
  · have h := (RobustDP.saddle_value M t (Robust.pointMass i) hq).2
    rwa [hs] at h
