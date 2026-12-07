-- Prove2me | solution 2 for Formalism.L2.DIV.nablaDeltaLocal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:52:00.629269+00:00
-- url     : https://prove2.me/submissions/e0f94869-ca69-41a0-8d21-19579ca9b718

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_26.hex_ec.Thm_Formalism_L2_DIV_nb_stab_nab
import Theorems.hex_ea.hex_cc.Thm_Formalism_L2_DIV_nb_stab_del
import Theorems.hex_02.hex_af.Thm_Formalism_L2_DIV_nb_comm_nab
import Theorems.hex_07.hex_19.Thm_Formalism_L2_DIV_nb_comm_del
import Theorems.hex_ea.hex_5c.Thm_Formalism_L2_DIV_nb_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
namespace Formalism.L2.DIV
theorem _root_.solution : NabDelLoc := by
  intro K _ _ ι _ n lam M hM w B hB
  exact ⟨nb_loc (nb_stab_nab lam) (nb_comm_nab lam) M hM w B hB, nb_loc (nb_stab_del lam) (nb_comm_del lam) M hM w B hB⟩
end Formalism.L2.DIV
