-- Prove2me | solution 1 for GlobalTheory.PrismS.phi_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:40:05.834276+00:00
-- url     : https://prove2.me/submissions/802f2a4e-f848-48f4-8c02-975bddf17e55

import Mathlib
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_a2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfPowLeOfPowLe
import Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfMapEqZero
import Theorems.hex_97.hex_ee.Thm_GlobalTheory_PrismS_act_X
import Theorems.hex_52.hex_b8.Thm_GlobalTheory_Cyc_act_X
import Theorems.hex_db.hex_98.Thm_GlobalTheory_Cyc_act_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.Cyc
open GlobalTheory GlobalTheory.PrismS
variable {l : ℕ} [hl : Fact l.Prime] {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ_[l] A]
  [Algebra ℤ_[l] B]
namespace GlobalTheory.PrismS
theorem _root_.solution : phi l A X = (1 + X) ^ l - 1 := (act_X _).trans ((act_laws l A).2.2.2.1 l)
end GlobalTheory.PrismS
