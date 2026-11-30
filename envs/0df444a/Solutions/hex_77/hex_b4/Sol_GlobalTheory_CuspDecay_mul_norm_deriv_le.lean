-- Prove2me | solution 1 for GlobalTheory.CuspDecay.mul_norm_deriv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:18.459556+00:00
-- url     : https://prove2.me/submissions/d60eb021-2a56-4592-af4a-1f9331235b89

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_56.hex_45.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsQuotHeightMulExpInfLe
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies MeasureTheory
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspDecay
open GlobalTheory.SmoothForms
namespace GlobalTheory.CuspDecay
theorem _root_.solution {f f₁ f₂ : ℝ → ℂ} (h₁ : ∀ t, HasDerivAt f (f₁ t) t) (h₂ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    {h B : ℝ} (hh : 0 ≤ h) (hB : ∀ t ∈ Set.Icc 0 h, ‖f₂ t‖ ≤ B) :
    h * ‖f₁ 0‖ ≤ ‖f h‖ + ‖f 0‖ + B * h * h := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hh⟩)
  have a1 : ∀ t ∈ Set.Icc 0 h, ‖f₁ t - f₁ 0‖ ≤ B * h := fun t ht => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f₁) (f' := f₂) (a := 0) (b := h) (C := B)
      (fun s _ => (h₂ s).hasDerivWithinAt) (fun s hs => hB s ⟨hs.1, hs.2.le⟩) t ht
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hB0)
  have a2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => f t - t • f₁ 0)
    (f' := fun t => f₁ t - f₁ 0) (a := 0) (b := h) (C := B * h)
    (fun s _ => by
      have := ((h₁ s).sub ((hasDerivAt_id s).smul_const (f₁ 0))).hasDerivWithinAt (s := Set.Icc 0 h)
      rwa [one_smul] at this)
    (fun s hs => a1 s ⟨hs.1, hs.2.le⟩) h ⟨hh, le_rfl⟩
  have e : h • f₁ 0 = f h - f 0 - (f h - h • f₁ 0 - (f 0 - (0 : ℝ) • f₁ 0)) := by rw [zero_smul]; ring
  have a3 : ‖h • f₁ 0‖ ≤ ‖f h‖ + ‖f 0‖ + B * h * (h - 0) := by
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) a2)
  rwa [norm_smul, Real.norm_of_nonneg hh, sub_zero] at a3
end GlobalTheory.CuspDecay
