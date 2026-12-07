-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilChoice.wchoice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:49.20311+00:00
-- url     : https://prove2.me/submissions/bbb6aff2-0af1-408e-8c91-0519e602bfee

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
import Theorems.hex_38.hex_e9.Thm_GlobalTheory_CompanionTheory_WeilChoice_rW_const_mul
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilChoice
namespace GlobalTheory.CompanionTheory.WeilChoice
theorem _root_.solution : Ad3.K.GL2LocalData.WChoice := by
  intro F _ _ _ _ _ _ _ χ hχ hχ1 E _ _ _ _ _ _ _ hfr hcont σ hσ η hη c Φ hΦ g t ht
  have h : ∃ t : Eˣ, Algebra.norm F (t : E) = (g.val).det := ⟨t, ht⟩
  have h0 : Algebra.norm F (h.choose : E) = (g.val).det := h.choose_spec
  have hne : Algebra.norm F (h.choose : E) ≠ 0 :=
    (h.choose.isUnit.map (Algebra.norm F : E →* F)).ne_zero
  obtain ⟨u, hu⟩ : ∃ u : Eˣ, t = h.choose * u := ⟨h.choose⁻¹ * t, by group⟩
  have hN : Algebra.norm F (u : E) = 1 := by
    have e : Algebra.norm F (h.choose : E) * Algebra.norm F (u : E) =
        Algebra.norm F (h.choose : E) * 1 := by
      rw [← map_mul, ← Units.val_mul, ← hu, ht, h0, mul_one]
    exact mul_left_cancel₀ hne e
  have hfun : (fun y => Φ (y * (t : E))) =
      fun y => (((c u)⁻¹ : ℂˣ) : ℂ) * Φ (y * (h.choose : E)) := by
    funext y
    rw [hu, Units.val_mul, ← mul_assoc]
    exact hΦ.2.2 u hN _
  have hcu : ((c u : ℂˣ) : ℂ) * (((c u)⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  show Wc χ σ (muE E χ) (lamE E χ η) c Φ g = _
  rw [Wc, dif_pos h, hfun, rW_const_mul, hu, map_mul, Units.val_mul]
  linear_combination (-(((c h.choose : ℂˣ) : ℂ) * (((modulus (g.val).det : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
      rW χ σ (muE E χ) (lamE E χ η) (g.val 0 0 / (g.val).det) (g.val 0 1)
        (g.val 1 0 / (g.val).det) (g.val 1 1) (fun x => Φ (x * (h.choose : E))) 1)) * hcu
end GlobalTheory.CompanionTheory.WeilChoice
