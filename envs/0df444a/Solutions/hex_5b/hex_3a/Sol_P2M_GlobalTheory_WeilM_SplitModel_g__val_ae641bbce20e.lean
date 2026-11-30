-- Prove2me | solution 1 for P2M_GlobalTheory_WeilM_SplitModel_g__val_ae641bbce20e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:29:22.563547+00:00
-- url     : https://prove2.me/submissions/962804c0-ee40-4ea7-bc99-1b9a0bb6df6e

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal Classical
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SplitModel
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.WeilM.SplitModel
theorem _root_.solution (J : Matrix ι ι (K × K)) (g : UG (sw K) J) :
    ((g₁ J g : GL ι K) : Matrix ι ι K) = ((g : GL ι (K × K)) : Matrix ι ι (K × K)).map Prod.fst := rfl
end GlobalTheory.WeilM.SplitModel
