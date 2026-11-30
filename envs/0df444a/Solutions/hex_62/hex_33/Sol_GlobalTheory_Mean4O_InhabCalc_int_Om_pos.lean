-- Prove2me | solution 1 for GlobalTheory.Mean4O.InhabCalc.int_Om_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:52:57.363027+00:00
-- url     : https://prove2.me/submissions/f9861523-987d-4cff-9da1-f2fdcbb4c3a7

import Mathlib
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_AnalyticForms_LeviForms_Energy
import Definitions.hex_a9.hex_bc.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProdProofB
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Theorems.hex_06.hex_79.Thm_GlobalTheory_Mean4O_InhabCalc_mInt_one_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero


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
theorem _root_.solution (h : ∃ σ, Nonempty (M.X σ)) : 0 < M.int (fun _ => M.Om) fun _ _ => 1 := by
  obtain ⟨σ₀, h⟩ := h
  refine mul_pos M.κ_pos (Finset.sum_pos' (fun σ _ => ?_) ⟨σ₀, Finset.mem_univ _, ?_⟩)
  · refine mIntNonneg _ _ (fun _ => (M.bd σ).2.2.1) (fun _ x j y hy w => ?_) _ fun _ => zero_le_one
    by_cases hw : w = 0
    · rw [hw, levi_zero]
    · exact ((M.bd σ).2.2.2.1 x j y hy w hw).le
  · exact mInt_one_pos _ _ (fun _ => (M.bd σ₀).2.2.1) fun _ => (M.bd σ₀).2.2.2.1
end GlobalTheory.Mean4O.InhabCalc
