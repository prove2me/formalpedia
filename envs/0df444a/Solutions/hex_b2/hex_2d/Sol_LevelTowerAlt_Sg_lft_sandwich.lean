-- Prove2me | solution 1 for LevelTowerAlt.Sg.lft_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:06:28.832293+00:00
-- url     : https://prove2.me/submissions/c93f377b-c29c-4c23-aa9e-ff2101244a7f

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Theorems.hex_4d.hex_19.Thm_LevelTowerAlt_Sg_det_ne
import Theorems.hex_1a.hex_2b.Thm_LevelTowerAlt_Sg_lft_mul
import Theorems.hex_60.hex_10.Thm_LevelTowerAlt_Sg_sandwich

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
    (h : (P * H * Pᴴ - (P * H * Pᴴ)ᵀ).det ≠ 0) :
    lft P * (P * H * Pᴴ - (P * H * Pᴴ)ᵀ) * (lft P)ᴴ = H := by
  obtain ⟨h1, h2⟩ := lft_mul (det_ne h)
  rw [sandwich, h1, h2]
  simp
end LevelTowerAlt.Sg
