-- Prove2me | solution 1 for LevelTowerAlt.Sg.sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:54:07.779584+00:00
-- url     : https://prove2.me/submissions/11fa83bc-b2b2-46f3-bca0-7cd7f882912b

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
theorem _root_.solution {k : Type} (P : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ) (H : Matrix (Fin g) (Fin g) ℂ)
    (X : Matrix k (Fin g ⊕ Fin g) ℂ) :
    X * (P * H * Pᴴ - (P * H * Pᴴ)ᵀ) * Xᴴ =
      (X * P) * H * (X * P)ᴴ - (X * Pᴴᵀ) * Hᵀ * (X * Pᴴᵀ)ᴴ := by
  rw [tr_eq, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
end LevelTowerAlt.Sg
