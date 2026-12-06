-- Prove2me | solution 2 for GlobalTheory.TypeAsm.termAmplitudeFactor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:30:35.107263+00:00
-- url     : https://prove2.me/submissions/c9c34477-7831-4345-84a0-eeebdbff46e7

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_e7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAmplitudeFactorNonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_56.hex_57.Thm_Formalism_MainNotions_KappaEndpoints_minor_norm_nonneg
import Theorems.hex_34.hex_ef.Thm_Formalism_MainNotions_KappaEndpoints_one_le_sigma_product


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints
open GlobalTheory GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TypeAsm
theorem _root_.solution {D : D7} (large₂ : SizeData₂ D) (CH Cs C : ℝ) (hC : 0 ≤ C) (j : ℕ) (δ : ℕ → D.host.E) :
    0 ≤ k2a large₂ CH Cs C j δ := by
  have hb : 0 < large₂.sc.b := Real.exp_pos _
  have hS : 0 ≤ k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j δ := le_trans zero_le_one (one_le_sigma_product _ j δ)
  unfold k2a
  refine mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hC (Nat.cast_nonneg _)) _)
    (Real.rpow_nonneg (minor_norm_nonneg j δ) _)) (Real.rpow_nonneg ?_ _)) (Real.rpow_nonneg hS _)
  unfold Formalism.MainNotions.S.Cnt.Hb
  exact Real.rpow_nonneg hb.le _
end GlobalTheory.TypeAsm
