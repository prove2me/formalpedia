-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.normal_form_hat_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:38:47.284019+00:00
-- url     : https://prove2.me/submissions/c9aba16b-224a-46aa-b333-a0c03a5d4eb1

import Definitions.hex_a0.hex_45.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NfTieHatSOf
import Definitions.hex_d2.hex_ee.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFCoreC
import Definitions.hex_e7.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaugeConstructionHolds
import Definitions.hex_00.hex_84.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NormalFormHatCompact
import Theorems.hex_64.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gauge_construction_holds
import Theorems.hex_20.hex_90.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfTieGen_of
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution : CompanionTheory.NFCpt.NFTieHatC := by
  intro Cb
  obtain ⟨Cc, H⟩ := nfTieGen_of Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gauge_construction_holds Cb
  refine ⟨Cc, fun Wp Wq _ _ _ _ _ _ P p hInD => ?_⟩
  obtain ⟨e, L, h1, h2, h3, h4⟩ := H Wp Wq P p hInD
  refine ⟨e, L, h1, h2, h3, fun Y w hw ee Q Lq hS => ?_⟩
  obtain ⟨m, b, u, C, h5, h6, h7⟩ := h4 Y w hw ee Q Lq hS
  exact ⟨m, b, u, C, h5, h6, fun F A hF hcc hA hc => h7 F A hF hcc hA (Or.inr hc)⟩
end Formalism.FourierDecayAlt.P.NormalFormRelations
