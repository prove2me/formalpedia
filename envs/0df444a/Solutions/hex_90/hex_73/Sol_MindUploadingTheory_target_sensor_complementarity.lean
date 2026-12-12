-- Prove2me | solution 1 for MindUploadingTheory.target_sensor_complementarity
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:17:16.767475+00:00
-- url     : https://prove2.me/submissions/cfae1b46-fb57-4dea-bcf8-0a8e6e345f4a

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Definitions.hex_c3.hex_d5.Def_MUT_QuadraticCovariance
open scoped BigOperators

open MindUploadingTheory

theorem solution :
    let C : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
    let K : Fin 1 → Fin 2 → ℝ := fun _ i => if i = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    let v : Fin 2 → ℝ := fun _ => 1
    taskCovarianceRisk C K = 1 ∧
    taskCovarianceRisk (sensorCovariance C u 1) K = 1 ∧
    taskCovarianceRisk (sensorCovariance C v 1) K = 2/3 ∧
    taskCovarianceRisk (sensorCovariance (sensorCovariance C u 1) v 1) K = 3/5 ∧
    taskCovarianceRisk C K - taskCovarianceRisk (sensorCovariance C v 1) K <
      taskCovarianceRisk (sensorCovariance C u 1) K -
        taskCovarianceRisk (sensorCovariance (sensorCovariance C u 1) v 1) K := by
  norm_num [taskCovarianceRisk, covQuadratic, sensorCovariance, covAction, Fin.sum_univ_two]
