-- Prove2me | solution 1 for GlobalTheory.HCComm.class_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:58:34.681298+00:00
-- url     : https://prove2.me/submissions/5145f6b7-9182-475c-acf4-b5b5bb741bfa

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBilinCyclic
import Definitions.hex_a1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlipSimilar
import Theorems.hex_d4.hex_d1.Thm_GlobalTheory_HCComm_flipG_conj
import Theorems.hex_ac.hex_d5.Thm_GlobalTheory_HCComm_toG_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCComm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.HCComm
theorem _root_.solution {n : ℕ} {α : Gn g n → ℂ} (hα : IsClass α) (M : Mt g n) :
    α (toG (flip M)) = α (toG M) := by
  by_cases hM : IsUnit M
  · have e1 : toG M = hM.unit := by
      unfold toG
      rw [dif_pos hM]
    have e2 : toG (flip M) = flipG hM.unit := by
      rw [← toG_coe (flipG hM.unit), flipG_coe, IsUnit.unit_spec]
    obtain ⟨p, hp⟩ := flipG_conj hM.unit
    rw [e1, e2, hp]
    exact hα _ _
  · have hF : ¬ IsUnit (flip M) := by
      intro h
      apply hM
      have e : flip (flip M) = ((flipG h.unit : Gn g n) : Mt g n) := by
        rw [flipG_coe, IsUnit.unit_spec]
      rw [flip_flip] at e
      rw [e]
      exact Units.isUnit _
    unfold toG
    rw [dif_neg hM, dif_neg hF]
end GlobalTheory.HCComm
