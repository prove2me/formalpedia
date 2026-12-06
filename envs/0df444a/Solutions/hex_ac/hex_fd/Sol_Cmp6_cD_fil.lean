-- Prove2me | solution 1 for Cmp6.cD_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:11:59.266649+00:00
-- url     : https://prove2.me/submissions/be8ba1d9-042e-4bb0-bce4-f7b23e64ec11

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_1d.hex_26.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_ThetaKernelDeRham_KerThetaEqSpanSymmTBdR
import Theorems.hex_fd.hex_0f.Thm_Cmp6_cD_algebraMap
import Theorems.hex_8a.hex_2f.Thm_Cmp6_ker_theta_eq_span_symm_tBdR
import Theorems.hex_c3.hex_dd.Thm_Cmp6_fil_transport
import Theorems.hex_41.hex_5e.Thm_GroundTheory_PAdicHodge_fil_eq_span_tBdR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution (a : ℤ) (x : Reformulated.AutPerF.BdR l (OC l)) :
    x ∈ Reformulated.AutPerF.BdR.fil l (OC l) a ↔ cD l x ∈ Formalism.Per6.FilD l a := by
  have h1 : Formalism.Per6.FilD l a = Submodule.span (Formalism.Per6.BdRp l)
      {(algebraMap (Formalism.Per6.BdRp l) (Formalism.Per6.BdR l) (tBdR l)) ^ a} := fil_eq_span_tBdR a
  rw [h1, Reformulated.AutPerF.BdR.fil_eq_span (ker_theta_eq_span_symm_tBdR l)]
  exact fil_transport (cPd l) (cD l) (cD_algebraMap l) (tBdR l) a x
end Cmp6
