-- Prove2me | solution 1 for Formalism.L2.DIV.nabDelDual_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T02:52:45.064871+00:00
-- url     : https://prove2.me/submissions/cc663ceb-11f0-4726-8485-a8ea861b075a

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_91.hex_c4.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NabDual
import Theorems.hex_be.hex_13.Thm_Formalism_L2_DIV_nabDelDual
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
theorem solution (hD : NabDelDescent) (hK : PairBDualK) : NabDelDual := by
  first
  | exact Formalism.L2.DIV.nabDelDual
  | (intros; exact Formalism.L2.DIV.nabDelDual)
  | (apply Formalism.L2.DIV.nabDelDual <;> first | assumption | infer_instance)
