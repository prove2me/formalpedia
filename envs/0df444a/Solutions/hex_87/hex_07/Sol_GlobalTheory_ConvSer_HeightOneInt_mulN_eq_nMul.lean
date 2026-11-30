-- Prove2me | solution 1 for GlobalTheory.ConvSer.HeightOneInt.mulN_eq_nMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:41:23.343626+00:00
-- url     : https://prove2.me/submissions/be420a79-67a7-4eea-ac0f-1ffce3001c59

import Mathlib
import Definitions.hex_11.hex_2c.Def_Formalism_UnipotentAdelicQuotients_JetMomFound
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
import Definitions.hex_44.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsoMultiplicative
import Definitions.hex_8b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsIsoGmOfMap
import Theorems.hex_ac.hex_da.Thm_GlobalTheory_ConvSer_nMul_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.HeightOneInt
namespace GlobalTheory.ConvSer.HeightOneInt
theorem _root_.solution {R : Type} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    JetMomFound.mulN F n = nMul F n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [JetMomFound.mulN, nMul_succ, ih]
end GlobalTheory.ConvSer.HeightOneInt
