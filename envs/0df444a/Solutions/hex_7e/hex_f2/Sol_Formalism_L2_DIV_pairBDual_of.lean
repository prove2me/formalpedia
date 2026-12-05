-- Prove2me | solution 1 for Formalism.L2.DIV.pairBDual_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:28:09.291205+00:00
-- url     : https://prove2.me/submissions/b3fe00da-26bd-4612-9eaa-bed6b8580a68

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Theorems.hex_8a.hex_0a.Thm_Formalism_L2_DIV_pairBDualK_of
import Theorems.hex_c0.hex_54.Thm_Formalism_L2_DIV_pairBDual_of_K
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
theorem solution : PairBDualStd → PairBDual := by
  exact fun h => pairBDual_of_K (pairBDualK_of h)
