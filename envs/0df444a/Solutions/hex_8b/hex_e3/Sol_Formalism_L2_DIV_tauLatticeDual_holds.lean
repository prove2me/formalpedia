-- Prove2me | solution 1 for Formalism.L2.DIV.tauLatticeDual_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T02:51:41.879559+00:00
-- url     : https://prove2.me/submissions/0a785bad-9099-488d-ba63-fbbe7ed15a44

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_30.hex_83.Thm_Formalism_L2_DIV_tauLatDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
theorem solution : TauLatDual := by
  first
  | exact Formalism.L2.DIV.tauLatDual
  | (intros; exact Formalism.L2.DIV.tauLatDual)
  | (apply Formalism.L2.DIV.tauLatDual <;> first | assumption | infer_instance)
