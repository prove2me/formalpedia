-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rDIdentSpec_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:23:34.51314+00:00
-- url     : https://prove2.me/submissions/8edd453b-17f4-4529-baf5-81a9f155a221

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Theorems.hex_a0.hex_f0.Thm_Formalism_FourierDecayAlt_P_CutSE_rAdj_thR
import Theorems.hex_33.hex_32.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_adj_of_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hY : RDSYReal) (h0 : RDSOpAv) (h1 : RDSOpR) (h2 : RDSOpRv) (h3 : RDSOpA)
    (hLin : RDSIpLin) (hC : RDSCoordAdj) (hF : RDSFnAdj) (hQ : RDSQQAdj) (hX : RDSXiTest) (hFd : RDSFund)
    (hS : RDSSection) (hP : RDSPair) (hRes : RDResRad) (hFF : RDOpFF) : RDIdentSpec := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr
  obtain ⟨Y, hYs, hYm, hYi, hY1⟩ := hY Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr
  obtain ⟨Θ0, o0, a0⟩ := h0 Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Y hYs hYm hYi hY1
  obtain ⟨Θ1, o1, a1⟩ := h1 Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Y hYs hYm hYi hY1
  obtain ⟨Θ2, o2, a2⟩ := h2 Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Y hYs hYm hYi hY1
  obtain ⟨Θ3, o3, a3⟩ := h3 Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Y hYs hYm hYi hY1
  have hO : ∀ j, OpProp1 D (![Θ0, Θ1, Θ2, Θ3] j) := by
    intro j; fin_cases j
    exacts [o0, o1, o2, o3]
  have hAp : ∀ j, RadApply1 (thR L st Y j) (![Θ0, Θ1, Θ2, Θ3] j) := by
    intro j; fin_cases j
    exacts [a0, a1, a2, a3]
  have hAd := rAdj_thR hLin hC hF hQ hX Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Y hYs hYi hY1
  refine ⟨Y, ![Θ0, Θ1, Θ2, Θ3], hYs, hYi, hY1, hO, ?_⟩
  intro j J hJ Φ hΦ x hx
  exact ⟨hAp j J hJ Φ hΦ x hx, rds_adj_of_apply hFd hS hP hRes hFF Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz'
    hπ hπ' hr _ _ (hO j) (hAd j) (hAp j) J hJ Φ hΦ x hx⟩
end Formalism.FourierDecayAlt.P.CutSE
