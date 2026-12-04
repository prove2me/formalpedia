-- Prove2me | solution 1 for Formalism.L2.Col.GSD.isSesq_pairAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:52.387257+00:00
-- url     : https://prove2.me/submissions/1bbd4389-ec61-4618-8c39-5100a8e3bb46

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Theorems.hex_02.hex_f1.Thm_Formalism_L2_Col_GSD_pairAt_add_left
import Theorems.hex_b4.hex_94.Thm_Formalism_L2_Col_GSD_pairAt_add_right
import Theorems.hex_d0.hex_08.Thm_Formalism_L2_Col_GSD_pairAt_smul_left
import Theorems.hex_19.hex_8c.Thm_Formalism_L2_Col_GSD_pairAt_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
namespace Formalism.L2.Col.GSD
theorem _root_.solution : IsSesq (fun v (x y : S.V) => S.pairAt v x y) := fun v =>
  ⟨S.pairAt_add_left v, S.pairAt_add_right v, S.pairAt_smul_left v, S.pairAt_smul_right v⟩
end Formalism.L2.Col.GSD
