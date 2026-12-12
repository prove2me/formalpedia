-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.cauchy_vs_fujiwara_qbeta_crossover
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:11:01.402241+00:00
-- url     : https://prove2.me/submissions/1eb9b54e-d8fd-4740-955b-fc9b82acab86

import Mathlib.Tactic
import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry
theorem solution (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    (p < q → fujiwaraQBetaPow4Num p q < cauchyQBetaNum p q ^ 4) ∧
    (p = q → fujiwaraQBetaPow4Num p q = cauchyQBetaNum p q ^ 4) ∧
    (q < p → cauchyQBetaNum p q ^ 4 < fujiwaraQBetaPow4Num p q) := by
  unfold fujiwaraQBetaPow4Num cauchyQBetaNum
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : p ^ 4 < q ^ 4 := pow_lt_pow_left₀ h hp (by norm_num)
    rw [if_pos h.le]
    have : 0 < q ^ 4 := by positivity
    split_ifs <;> nlinarith
  · subst h
    have : 0 < p ^ 4 := by positivity
    rw [if_pos le_rfl, if_neg (by nlinarith)]; ring
  · have h1 : q ^ 4 < p ^ 4 := pow_lt_pow_left₀ h hq.le (by norm_num)
    rw [if_neg (by omega), if_neg (by nlinarith [pow_pos hq 4])]
    have h2 : (q + p) ^ 4 < (p + p) ^ 4 := pow_lt_pow_left₀ (by omega) (by omega) (by norm_num)
    nlinarith
