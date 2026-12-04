-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.herClassesOfPartsD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:20:46.451987+00:00
-- url     : https://prove2.me/submissions/805712cc-889b-49c0-b321-b4afbe7ae978

import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_7a.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfParts
import Definitions.hex_8f.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopDensNonnegOfKappa
import Definitions.hex_c0.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SignedCoordinateEqSignSmul
import Definitions.hex_57.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfWaveQQ
import Definitions.hex_84.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvSelf
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_c0.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfZeta
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_cf.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfPartsC
import Theorems.hex_ce.hex_01.Thm_Formalism_FourierDecayAlt_P5_formSesqOfInt
import Theorems.hex_fe.hex_5b.Thm_Formalism_FourierDecayAlt_P5_herK_jf
import Theorems.hex_59.hex_b4.Thm_Formalism_FourierDecayAlt_P5_herK_sliceIn
import Theorems.hex_d0.hex_dc.Thm_Formalism_FourierDecayAlt_P5_herK_waveK
import Theorems.hex_b7.hex_f9.Thm_Formalism_FourierDecayAlt_P5_herK_waveZ
import Theorems.hex_78.hex_5b.Thm_Formalism_FourierDecayAlt_P5_radJFExists
import Theorems.hex_97.hex_45.Thm_Formalism_FourierDecayAlt_P5_topDensNonnegOfKappa
import Theorems.hex_d2.hex_11.Thm_Formalism_FourierDecayAlt_P5_topTwistDensOfZeta
import Theorems.hex_9e.hex_71.Thm_Formalism_FourierDecayAlt_P5_xKappaOfNF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution : HerClassesOfPartsD := by
  intro hNF hKP hZS hAn Wp Wq _ _ _ _ _ _ S _ _ P z z' π π' X μ L st l0 D A mm hD hl1 hl2 hz hz' hπ hπ' _ _
  obtain ⟨hAdj, hSD, hFI, hCor⟩ := hAn Wp Wq S P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ'
  have hXK := xKappaOfNF hNF hKP Wp Wq P z z' π π' X μ L st l0 hD
  have hTD := topDensNonnegOfKappa Wp Wq S P z z' π π' X μ L st l0 (herK S P z z' π π' L st l0 D) hD hl1 hl2 hXK
  have hTT := topTwistDensOfZeta hZS Wp Wq S P z z' π π' X μ L st l0 (herK S P z z' π π' L st l0 D) hD
  have hFS := formSesqOfInt Wp Wq S P z z' π π' μ L st l0 _ hFI
  refine ⟨herK S P z z' π π' L st l0 D, hAdj, hTD, ?_, herK_sliceIn, hSD, herK_waveK, hFS, hCor, ?_⟩
  · intro w hw s Wv Wv' hW hW' x y hx hy c hc
    exact ⟨herK_waveZ w hw s Wv Wv' hW hW' x hx, hTT w hw s Wv Wv' hW hW' x y hx hy c hc⟩
  · intro F ε hε hF hG
    obtain ⟨Φ, hΦ⟩ := radJFExists Wp Wq P z z' π π' D F hD.1 hz hz' hπ hπ' ⟨hF, ε, hε, hG⟩
    exact ⟨Φ, herK_jf F ⟨hF, ε, hε, hG⟩ Φ hΦ, hΦ⟩
end Formalism.FourierDecayAlt.P5
