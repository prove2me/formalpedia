-- Prove2me | solution 1 for GlobalTheory.HWL.BanachModel.away_OL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:06:58.731467+00:00
-- url     : https://prove2.me/submissions/6688b6e6-9bbe-4647-98ff-5777397c234c

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_7c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDeRhamFiltrationOfForallAinfLattice
import Definitions.hex_78.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormedAway
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffTensorAcrisWithFrobeniusGaloisStatement
import Definitions.hex_95.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBanachModelTensorAcris
import Theorems.hex_d2.hex_4c.Thm_GlobalTheory_HWL_BanachModel_norm_l
import Theorems.hex_38.hex_8c.Thm_GlobalTheory_HWL_BanachModel_exists_scale
import Theorems.hex_f4.hex_69.Thm_GlobalTheory_HWL_BanachModel_away_sub
import Theorems.hex_e7.hex_fa.Thm_GlobalTheory_Per_Val_mem_OL_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.BanachModel
namespace GlobalTheory.HWL.BanachModel
theorem _root_.solution {l : ℕ} [Fact l.Prime] (LL : FinExt l) :
    IsLocalization.Away ((l : ℕ) : ↥(OL LL)) ↥LL.1 := by
  refine away_sub (OL LL) (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero) fun x => ?_
  obtain ⟨m, hm⟩ := exists_scale (Fact.out : l.Prime).two_le (norm_l LL) x
  exact ⟨m, (GlobalTheory.Per.Val.mem_OL_iff LL _).mpr hm⟩
end GlobalTheory.HWL.BanachModel
