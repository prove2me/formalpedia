-- Prove2me | solution 1 for GlobalTheory.BKReal.frobOA_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:24:16.032174+00:00
-- url     : https://prove2.me/submissions/ab789e25-9367-4d07-9345-2959373fd6c8

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUltrametricDistFinExt
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Theorems.hex_79.hex_2c.Thm_GlobalTheory_Cyc_IoMap_frobA_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
variable {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
namespace GlobalTheory.BKReal
theorem _root_.solution (o : O) (w : Ainf l) :
    frobOA l O (o ⊗ₜ w) = o ⊗ₜ WittVector.frobenius w :=
  congrArg (fun y : Ainf l => o ⊗ₜ[ℤ_[l]] y) (GlobalTheory.Cyc.IoMap.frobA_apply l w)
end GlobalTheory.BKReal
