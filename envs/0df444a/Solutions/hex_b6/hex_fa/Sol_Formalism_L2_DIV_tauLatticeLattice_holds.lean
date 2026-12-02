-- Prove2me | solution 1 for Formalism.L2.DIV.tauLatticeLattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T03:02:33.441154+00:00
-- url     : https://prove2.me/submissions/351e9fc1-89fa-47f3-b56c-34bb226a001a

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_11.hex_ff.Thm_Formalism_L2_DIV_tauLatLattice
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
theorem solution : TauLatLattice := by
  first
  | exact Formalism.L2.DIV.tauLatLattice
  | (intros; exact Formalism.L2.DIV.tauLatLattice)
  | (apply Formalism.L2.DIV.tauLatLattice <;> first | assumption | infer_instance)
