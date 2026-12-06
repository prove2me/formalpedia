-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutSE.jSliceGenC_of_sob2_meas_locality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:12.486924+00:00
-- url     : https://prove2.me/submissions/61b55f18-b31d-48b7-ab18-5774a5c5f53c

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
import Definitions.hex_66.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
import Theorems.hex_3f.hex_47.Thm_Formalism_FourierDecayAlt_P_CutSE_slDom_of_loc
import Theorems.hex_8c.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutSE_seven_derivatives_of_word_operator
import Theorems.hex_5d.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutSE_wOp_lcJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hS : JSSob2) (hM : JSMeas) (hL : SpectralL2Locality) : JSliceGenC := by
  intro Wp Wq _ _ _ _ _ _ S _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' l hl c hc Ψ hΨ
  refine ⟨hΨ.1, fun js t0 ht0 => ?_⟩
  refine slDom_of_loc hS hM X μ hD.2.1 l c (wOp X l js Ψ) (wOp_lcJ X l js Ψ hΨ.1) t0 ht0 fun i => ?_
  rw [seven_derivatives_of_word_operator]
  exact hL Wp Wq S P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' l hl c hc Ψ hΨ (wlist7 i ++ js) t0 ht0
end Formalism.FourierDecayAlt.P.CutSE
