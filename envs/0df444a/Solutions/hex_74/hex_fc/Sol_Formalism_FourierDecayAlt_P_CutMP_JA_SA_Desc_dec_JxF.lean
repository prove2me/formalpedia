-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc.dec_JxF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:46:30.027202+00:00
-- url     : https://prove2.me/submissions/824eb442-e317-420b-8c02-9171d73c83ab

import Definitions.hex_ca.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASectionCut
import Definitions.hex_35.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_4d.hex_58.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecDesc
import Theorems.hex_97.hex_9e.Thm_Formalism_FourierDecayAlt_P_B6_rho_eq
import Theorems.hex_e7.hex_60.Thm_Formalism_FourierDecayAlt_P_Mx3_rho_eq
import Theorems.hex_4a.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx4_rho_eq
import Theorems.hex_f4.hex_59.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_rho_eq
import Theorems.hex_e7.hex_5f.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_cF_eq
import Theorems.hex_73.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_rho_eq
import Theorems.hex_f9.hex_8d.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_uL_eq
import Theorems.hex_25.hex_94.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_uL_iH
import Theorems.hex_4c.hex_95.Thm_Formalism_FourierDecayAlt_P_Qx4_iH_eq
import Theorems.hex_d5.hex_e2.Thm_Formalism_FourierDecayAlt_P_Qx4_up_inv
import Theorems.hex_98.hex_af.Thm_Formalism_FourierDecayAlt_P_SandwichRhoAction_rho_eq
import Theorems.hex_fd.hex_25.Thm_P2M_Formalism_FourierDecayAlt_P_Qx4_inv_inv__225f23d156f5
import Theorems.hex_09.hex_16.Thm_PI_StabPairs_Conv_rho_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc
open Formalism.FourierDecayAlt.P.Qx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc
theorem _root_.solution {l : Fin r} {g u g₁ u' : Mx k r} {c' : ℂ} (h : Dec k r l g c' u g₁ u')
    (z z' : Fin (2 * r + k + 1) → ℂ) (Φ : Fn k r (Wq →L[ℂ] Wp)) (c : Fin r → ℂ) :
    JxF l z z' Φ c g = (psi k r z cStd u * psi k r z' cStd u') • Φ (Function.update c l c') g₁ := by
  unfold JxF
  rw [h.uL_eq, h.uL_iH, h.cF_eq, h.rho_eq, iH_eq (up_inv h.hu').1.1, inv_inv' h.hu'.1.1]
end Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc
