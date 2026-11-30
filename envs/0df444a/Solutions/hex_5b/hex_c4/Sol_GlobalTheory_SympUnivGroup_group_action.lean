-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.group_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:40:11.572485+00:00
-- url     : https://prove2.me/submissions/a30e8045-6787-4576-bf16-40e9b4402ce4

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
import Theorems.hex_48.hex_5a.Thm_GlobalTheory_SympUnivGroup_cx_one
import Theorems.hex_d9.hex_3e.Thm_GlobalTheory_SympUnivGroup_cx_zero
import Theorems.hex_cc.hex_f1.Thm_GlobalTheory_SympUnivGroup_den_eq
import Theorems.hex_eb.hex_a1.Thm_GlobalTheory_SympUnivGroup_moeb_eq
import Theorems.hex_95.hex_ff.Thm_GlobalTheory_SympUnivGroup_det_den_ne
import Theorems.hex_07.hex_31.Thm_GlobalTheory_SympUnivGroup_moeb_symm
import Theorems.hex_30.hex_7f.Thm_GlobalTheory_SympUnivGroup_den_mul
import Theorems.hex_2d.hex_50.Thm_GlobalTheory_SympUnivGroup_moeb_mul
import Theorems.hex_40.hex_1d.Thm_GlobalTheory_SympUnivGroup_tauU_symPart
import Theorems.hex_dd.hex_7f.Thm_GlobalTheory_SympUnivGroup_symPart_tauU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}
namespace GlobalTheory.SympUnivGroup
theorem _root_.solution : ∀ g : ℕ, (∀ P ∈ cov (siegel g) g, actU 1 P = P) ∧
    (∀ γ γ' : Sp g, ∀ P ∈ cov (siegel g) g, actU (γ * γ') P = actU γ (actU γ' P)) := by
  intro g
  refine ⟨fun P _ => ?_, fun γ γ' P hP => ?_⟩
  · have h1 : (1 : Sp g).mat = 1 := rfl
    have b11 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₁₁ = 1 := by
      ext i j; simp [toBlocks₁₁, one_apply]
    have b12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₁₂ = 0 := by
      ext i j; simp [toBlocks₁₂, one_apply]
    have b21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₁ = 0 := by
      ext i j; simp [toBlocks₂₁, one_apply]
    have b22 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₂ = 1 := by
      ext i j; simp [toBlocks₂₂, one_apply]
    have hden : den 1 (tauU P.1) = 1 := by
      rw [den_eq, h1, b21, b22, cx_zero, cx_one, Matrix.zero_mul, zero_add]
    have hmoeb : moeb 1 (tauU P.1) = tauU P.1 := by
      rw [moeb_eq, hden, h1, b11, b12, cx_zero, cx_one, Matrix.one_mul, add_zero, inv_one,
        Matrix.mul_one]
    simp only [actU, hmoeb, hden, inv_one, vecMul_one, symPart_tauU]
  · have hτ : IsSiegel (tauU P.1) := hP.1
    have hd := det_den_ne γ' hτ
    have hsym := moeb_symm γ' hτ.1 hd
    simp only [actU, tauU_symPart hsym, moeb_mul γ γ' hd, den_mul γ γ' hd, vecMul_vecMul,
      Matrix.mul_inv_rev]
end GlobalTheory.SympUnivGroup
