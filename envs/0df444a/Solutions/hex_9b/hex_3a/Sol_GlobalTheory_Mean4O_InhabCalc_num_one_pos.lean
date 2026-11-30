-- Prove2me | solution 1 for GlobalTheory.Mean4O.InhabCalc.num_one_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:57.759148+00:00
-- url     : https://prove2.me/submissions/4607c692-c120-4c3c-9978-cb3f62da4436

import Mathlib
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_AnalyticForms_LeviForms_Energy
import Definitions.hex_a9.hex_bc.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProdProofB
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Theorems.hex_62.hex_33.Thm_GlobalTheory_Mean4O_InhabCalc_int_Om_pos
import Theorems.hex_ec.hex_a3.Thm_P2M_GlobalTheory_Mean4O_InhabCalc_int_congr___8f20d032782d
import Theorems.hex_6d.hex_9d.Thm_GlobalTheory_Mean4O_InhabCalc_smooth_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InhabCalc
variable {e : ℕ} (M : Man e)
variable {I : Type} [Fintype I] (P : I → M.Pot)
variable (hP : ∀ i σ, IsPotential (M.A σ) (P i σ))
namespace GlobalTheory.Mean4O.InhabCalc
theorem _root_.solution (i : I) (hi : P i = M.Om) (h : ∃ σ, Nonempty (M.X σ)) :
    0 < (calcOf M P hP).num (Fin.cons ((calcOf M P hP).ar fun _ _ => 1) fun _ => cls M P hP i) := by
  rw [(calcOf M P hP).num_ar _ (smooth_one M)]
  rw [int_congr_φ M (Q := fun _ => M.Om) (fun _ σ => by rw [first_chern_class_potential, hi])]
  exact int_Om_pos M h
end GlobalTheory.Mean4O.InhabCalc
