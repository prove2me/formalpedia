-- Prove2me | solution 1 for CompanionTheory.WaveGrid.asymptotic_equal_types
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:03:54.254568+00:00
-- url     : https://prove2.me/submissions/80adfac8-166f-4488-871c-cbc807bd9edc

import Definitions.hex_c3.hex_32.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_NormalFormTopDomination
import Definitions.hex_86.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_UpdateEqUMinus
import Definitions.hex_51.hex_23.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_LimStepsOf
import Definitions.hex_50.hex_6f.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_SmoothCoefficientBessel
import Definitions.hex_fd.hex_fe.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EndpointDifferentTypesThreshold
import Theorems.hex_10.hex_7b.Thm_CompanionTheory_LimBd_Main_zuckDualT_of_zuckDual
import Theorems.hex_68.hex_93.Thm_CompanionTheory_LimBd_Main_zuckT_of_zuck
import Theorems.hex_56.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutBPEq_CompactFormNormalFormDomination_thmBpAt_eqR_top
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBPEq
open CompanionTheory.LimBd.Main (ZuckT ZuckDualT zuckT_of_zuck zuckDualT_of_zuckDual)
namespace CompanionTheory.WaveGrid
theorem _root_.solution : AsmEq := by
  intro Cb C₃ CΛ C₀ hC₃ hCΛ hC₀
  obtain ⟨C₄, c₃, Cc, Cc', Cc'', h⟩ := CutBPEq.CompactFormNormalFormDomination.thmBpAt_eqR_top Cb C₃ CΛ C₀ hC₃ hCΛ hC₀
  refine ⟨C₄, c₃, Cc, Cc', Cc'', ?_⟩
  intro P Wp Wq _ _ _ _ _ _ p f b n₀ S Λ A₀ p₀ χ nnp nnm Yp Ym K N hb hΛ hΛb hT hn₀ hp₀ hK hKN hχ hnp hnm hDp hDm hf
    hfA _ _
  exact h P Wp Wq p f b n₀ S Λ A₀ p₀ χ nnp nnm Yp Ym K N hb hΛ hΛb hT hn₀ hp₀ hK hKN hχ hnp hnm hDp hDm hf hfA
end CompanionTheory.WaveGrid
