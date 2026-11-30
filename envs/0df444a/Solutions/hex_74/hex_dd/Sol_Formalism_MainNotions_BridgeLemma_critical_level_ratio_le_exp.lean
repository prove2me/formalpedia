-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.critical_level_ratio_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:54:46.267136+00:00
-- url     : https://prove2.me/submissions/76454540-6d5d-466f-9054-54d88de2fe9a

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Theorems.hex_09.hex_9c.Thm_Formalism_MainNotions_BridgeLemma_v_ge_of_hyp
import Theorems.hex_9a.hex_f2.Thm_Formalism_MainNotions_BridgeLemma_ka_pos_of
import Theorems.hex_92.hex_bc.Thm_Formalism_MainNotions_BridgeLemma_gg_pos
import Theorems.hex_5c.hex_97.Thm_Formalism_MainNotions_BridgeLemma_VV_pos
import Theorems.hex_95.hex_b5.Thm_Formalism_MainNotions_BridgeLemma_last_shifted_parameter_eq
import Theorems.hex_8a.hex_cd.Thm_Formalism_FourierDecayAlt_P_critical_threshold_words
import Theorems.hex_e8.hex_74.Thm_Formalism_MainNotions_BridgeLemma_Tcrit_eq
import Theorems.hex_5e.hex_ea.Thm_Formalism_MainNotions_BridgeLemma_Vand_u
import Theorems.hex_93.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_cfg_ok
import Theorems.hex_e3.hex_d3.Thm_Formalism_MainNotions_BridgeLemma_cfg_small
import Theorems.hex_8d.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_isWord_deOf
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT C1 : ℝ} (h40 : 40 ≤ Cl)
    (hC1 : Real.exp (3 / 4) ≤ C1) : LocalBesselAndTopKernel.SecondBoundHyp D large₂ C0 C' Cl Cg cb Cu cT CT C1 := by
  rintro ⟨hD, hH, -⟩ u u' τ
  have ok := cfg_ok hD hH τ
  have sm := cfg_small hH h40 τ
  have hka := ka_pos_of (v_ge_of_hyp hH)
  have hrd : 0 < D.host.rdE := Formalism.MainNotions.S.rdE_pos D
  have hTW := Formalism.FourierDecayAlt.P.critical_threshold_words (cfgOf D τ) (deOf D u) (deOf D u') D.host.ka D.host.rdE
    (gg D) (VV D τ) ok sm.hvth (isWord_deOf D u) (isWord_deOf D u') hka hrd (gg_pos D) (VV_pos D τ)
  rw [← Tcrit_eq D u τ hka.le, ← Tcrit_eq D u' τ hka.le, ← Vand_u D u τ (last_shifted_parameter_eq hD u τ),
    ← Vand_u D u' τ (last_shifted_parameter_eq hD u' τ)]
  exact le_trans (le_of_eq hTW.1) (hTW.2.2.trans hC1)
end Formalism.MainNotions.BridgeLemma
