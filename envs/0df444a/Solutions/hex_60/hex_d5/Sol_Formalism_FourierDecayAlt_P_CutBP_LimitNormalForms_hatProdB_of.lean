-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.hatProdB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:21:53.351522+00:00
-- url     : https://prove2.me/submissions/c43c0f54-ea26-48b5-ac88-c1c33a5aba73

import Definitions.hex_3e.hex_09.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_OpLocal
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Theorems.hex_da.hex_12.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_tt_eq
import Theorems.hex_5c.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_hat
import Theorems.hex_e8.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution (hA : CapAB) (hR : CapRB) (h0 : JDHatBdd) (h1 : ResidueSplittingModelAlgebra) (h2 : MirrorResidueSplittingModelAlgebra)
    (h3 : JDHatLagrange) (h4 : JDHatNodes) : HatProdB := by
  intro Wp Wq _ _ _ _ _ _ P Bs hpl hk e he hQ L hL w hw
  have hTT : 0 ≤ P.TT := by rw [tt_eq hpl]; exact (mul_pos Bs.T_pos Bs.T'_pos).le
  exact realX_prod hpl (h0 P L hTT hL)
    (realX_hat h1 h2 h3 h4 hL (hA Wp Wq P Bs hpl hk e he L hL) (hR Wp Wq P Bs hpl hk e he hQ L hL)) w hw
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
