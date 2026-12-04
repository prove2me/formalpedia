-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.cjD_phR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:18:59.825985+00:00
-- url     : https://prove2.me/submissions/9f79d454-cb36-4e48-bb74-8c3ce9ca3e36

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Theorems.hex_42.hex_fd.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_evD_phR
import Theorems.hex_1d.hex_16.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_evD_phRb
import Theorems.hex_2b.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_cjD
import Theorems.hex_2d.hex_4b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_extD
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open scoped ComplexConjugate Matrix
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn
theorem _root_.solution : cjD P (phR P) = phRb P :=
  extD P fun q => by
    rw [evD_cjD, evD_phR P, evD_phRb P, map_mul, map_prod, map_prod]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => Complex.conj_conj _
    · exact Finset.prod_congr rfl fun i _ => map_inv₀ _ _
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn
