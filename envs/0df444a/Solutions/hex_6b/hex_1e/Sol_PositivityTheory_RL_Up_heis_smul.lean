-- Prove2me | solution 1 for PositivityTheory.RL.Up.heis_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:50:08.956108+00:00
-- url     : https://prove2.me/submissions/667ea659-a6c7-4426-bc1a-b6bbaf136c00

import Mathlib
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_52.hex_55.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieH
import Theorems.hex_f8.hex_8e.Thm_PositivityTheory_RL_Up_lineSign_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical Real
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Complex MvPolynomial
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {P Q R S : ℕ}
theorem solution (z : ℂ) (c : Matrix (Ix P Q) (Ix R S) ℂ) : heisOp (z • c) = ((Real.sqrt (2 * π) : ℝ) : ℂ) •
    (z • (∑ l : Ln P Q R S, c l.1 l.2 • raiB l) - star z • ∑ l : Ln P Q R S,
      (((eps l.1 * eps l.2 : ℝ) : ℂ) * star (c l.1 l.2)) • lowB l) := by
  rw [heisOp, Finset.smul_sum (r := z), Finset.smul_sum (r := star z), ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [lineSign_eq, Matrix.smul_apply, smul_eq_mul, star_mul', smul_smul]
  congr 2
  ring
