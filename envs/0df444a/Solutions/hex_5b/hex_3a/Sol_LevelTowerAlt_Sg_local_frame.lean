-- Prove2me | solution 1 for LevelTowerAlt.Sg.local_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:48.107303+00:00
-- url     : https://prove2.me/submissions/f02db225-e7a4-4a23-b86d-a82d1a3602fd

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Theorems.hex_61.hex_f8.Thm_LevelTowerAlt_Sg_MS_const
import Theorems.hex_b1.hex_28.Thm_LevelTowerAlt_Sg_MS_mono
import Theorems.hex_f6.hex_bd.Thm_LevelTowerAlt_Sg_MS_inv
import Theorems.hex_4d.hex_19.Thm_LevelTowerAlt_Sg_det_ne
import Theorems.hex_1a.hex_2b.Thm_LevelTowerAlt_Sg_lft_mul
import Theorems.hex_b2.hex_2d.Thm_LevelTowerAlt_Sg_lft_sandwich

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
variable {P : (Fin n → ℂ) → Matrix (Fin g ⊕ Fin g) (Fin g) ℂ} {H : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
  {K : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ}
namespace LevelTowerAlt.Sg
theorem _root_.solution (hU : IsOpen U) (hP : MS ℂ U P) (hK : K.det ≠ 0)
    (he : ∀ t ∈ U, P t * H t * (P t)ᴴ - (P t * H t * (P t)ᴴ)ᵀ = K) {t0 : Fin n → ℂ} (ht0 : t0 ∈ U) :
    ∃ (V : Set (Fin n → ℂ)) (G : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ),
      IsOpen V ∧ t0 ∈ V ∧ V ⊆ U ∧ MS ℂ V G ∧ G t0 = 1 ∧ (∀ t ∈ V, G t * C * P t = 1) ∧ C * K * Cᴴ = H t0 := by
  have hK0 : (P t0 * H t0 * (P t0)ᴴ - (P t0 * H t0 * (P t0)ᴴ)ᵀ).det ≠ 0 := by rw [he t0 ht0]; exact hK
  have h1 := (lft_mul (det_ne hK0)).1
  have hG : MS ℂ U (fun t => lft (P t0) * P t) := (MS.const _).mul hP
  have hV : IsOpen (U ∩ (fun t => (lft (P t0) * P t).det) ⁻¹' {0}ᶜ) :=
    hG.det.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  refine ⟨_, fun t => (lft (P t0) * P t)⁻¹, lft (P t0), hV, ⟨ht0, ?_⟩, Set.inter_subset_left,
    (hG.mono Set.inter_subset_left).inv fun t ht => ht.2, ?_, fun t ht => ?_, ?_⟩
  · simp [h1]
  · simp [h1]
  · rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 ht.2)]
  · rw [← he t0 ht0, lft_sandwich hK0]
end LevelTowerAlt.Sg
