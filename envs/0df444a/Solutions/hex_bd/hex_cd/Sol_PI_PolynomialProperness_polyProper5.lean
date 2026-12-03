-- Prove2me | solution 1 for PI.PolynomialProperness.polyProper5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:12:12.895161+00:00
-- url     : https://prove2.me/submissions/7ca95d29-05fd-4bf1-9186-8821bfe8963e

import Definitions.hex_6f.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_PolyProperOfMx
import Definitions.hex_48.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_MXMulVecMid
import Definitions.hex_62.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_PolyProper5OfSteps
import Theorems.hex_04.hex_8b.Thm_PI_PolynomialProperness_polyProper5_of_steps
import Theorems.hex_fb.hex_a5.Thm_Formalism_FourierDecayAlt_P_unipotent_map_frame
import Theorems.hex_2b.hex_72.Thm_P2M_PI_PolynomialProperness_frameSg__of_34c40b5599d2
import Theorems.hex_78.hex_dc.Thm_PI_PolynomialProperness_TauN_neFacts
import Theorems.hex_e2.hex_08.Thm_PI_PolynomialProperness_coreInst_of
import Theorems.hex_df.hex_75.Thm_PI_PolynomialProperness_fmulBound
import Theorems.hex_9f.hex_e1.Thm_PI_PolynomialProperness_frameS_of
import Theorems.hex_5d.hex_b8.Thm_PI_PolynomialProperness_frameSg_of
import Theorems.hex_08.hex_78.Thm_PI_PolynomialProperness_gnFacts
import Theorems.hex_21.hex_db.Thm_PI_PolynomialProperness_gvGroup
import Theorems.hex_c7.hex_17.Thm_PI_PolynomialProperness_hpkInvol
import Theorems.hex_68.hex_6a.Thm_PI_PolynomialProperness_isoCore
import Theorems.hex_58.hex_ce.Thm_PI_PolynomialProperness_mxFacts
import Theorems.hex_f4.hex_cf.Thm_PI_PolynomialProperness_normInv
import Theorems.hex_d6.hex_14.Thm_PI_PolynomialProperness_second_order_norm_bound
import Theorems.hex_ac.hex_5e.Thm_PI_PolynomialProperness_tauMem_of
import Theorems.hex_db.hex_8e.Thm_PI_PolynomialProperness_unitriangular_inverse_bound
import Theorems.hex_d2.hex_a6.Thm_PI_PolynomialProperness_zhatMove
import Theorems.hex_f9.hex_a1.Thm_frameInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2
open scoped ComplexConjugate
noncomputable section
open PI PI.PolynomialProperness
namespace PI.PolynomialProperness
theorem _root_.solution : PolyProper5 :=
  polyProper5_of_steps gvGroup normInv gnFacts fmulBound zhatMove
    (frameS_of Formalism.FourierDecayAlt.P.unipotent_map_frame gvGroup)
    (frameSg_of Formalism.FourierDecayAlt.P.unipotent_map_frame (tauMem_of mxFacts TauN.neFacts) gvGroup)
    (frameSg'_of Formalism.FourierDecayAlt.P.unipotent_map_frame (tauMem_of mxFacts TauN.neFacts) gvGroup)
    (unitriangular_inverse_bound second_order_norm_bound)
    (coreInst_of isoCore hpkInvol gnFacts frameInd)
end PI.PolynomialProperness
