-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.std_cloud_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:58.618751+00:00
-- url     : https://prove2.me/submissions/b70c7e7c-14dd-465f-9eea-0bc4cd3e48b0

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Theorems.hex_46.hex_6e.Thm_Formalism_MainNotions_BridgeLemma_std_lamD_cloud
import Theorems.hex_e6.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_std_Del_pos
import Theorems.hex_ff.hex_33.Thm_Formalism_MainNotions_BridgeLemma_std_sizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (H : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (hCl : 8 ≤ Cl) (τ : D.what₂.Tau)
    (s : Fin (2 * D.R.rS + D.R.k + 1)) (h : s.val < D.R.k - 1) :
    0 ≤ lamD D τ s ∧ lamD D τ s ≤ bOne D τ 1 / 8 := by
  obtain ⟨_, _, _, _, _, _, _, h8, _⟩ := H.1
  obtain ⟨d1, _⟩ := H.2.1
  obtain ⟨hm8, _, _, _, _⟩ := std_sizes H hCl
  rw [std_lamD_cloud D τ s h]
  have hv := d1 τ (s.val + 1) (by omega) (by omega)
  have hb := h8 τ 1 le_rfl (by have := D.R.two_le_m; omega)
  have hD := std_Del_pos D
  have hkD : 0 ≤ (D.R.k : ℝ) * (D.s.Del : ℝ) := by positivity
  have h64 : 64 ≤ Cl * (D.R.m : ℝ) := by nlinarith
  refine ⟨hv.1, ?_⟩
  have : 64 * ((D.R.k : ℝ) * (D.s.Del : ℝ)) ≤ bOne D τ 1 := by
    refine le_trans ?_ hb
    have := mul_le_mul_of_nonneg_right h64 hkD
    nlinarith
  have hv2 := hv.2
  linarith
end Formalism.MainNotions.BridgeLemma
