-- Prove2me | solution 1 for LevelTowerAlt.Sg.det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:55:42.21627+00:00
-- url     : https://prove2.me/submissions/0af22970-5e4c-43b1-ac7f-c9b5791b7345

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Theorems.hex_15.hex_69.Thm_LevelTowerAlt_Sg_tr_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {n : ℕ} {U : Set (Fin n → ℂ)} {l m : Type}
variable {g : ℕ}
namespace LevelTowerAlt.Sg
theorem _root_.solution {P : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ} {H : Matrix (Fin g) (Fin g) ℂ}
    (h : (P * H * Pᴴ - (P * H * Pᴴ)ᵀ).det ≠ 0) : (fromCols P Pᴴᵀ).det ≠ 0 := by
  have e : P * H * Pᴴ - (P * H * Pᴴ)ᵀ = fromCols P Pᴴᵀ * fromRows (H * Pᴴ) (-(Hᵀ * (Pᴴᵀ)ᴴ)) := by
    rw [fromCols_mul_fromRows, tr_eq, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc, sub_eq_add_neg]
  rw [e, det_mul] at h
  exact left_ne_zero_of_mul h
end LevelTowerAlt.Sg
