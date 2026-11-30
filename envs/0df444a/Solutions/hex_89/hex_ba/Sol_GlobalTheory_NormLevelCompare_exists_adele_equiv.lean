-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.exists_adele_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:49:36.321122+00:00
-- url     : https://prove2.me/submissions/0190da96-ca25-49d7-b0cf-ed5d44359221

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_f0.hex_b7.Thm_GlobalTheory_NormLevelCompare_exists_local
import Theorems.hex_b9.hex_5b.Thm_GlobalTheory_NormLevelCompare_exists_adele_equiv_of_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
open Rat.HeightOneSpectrum
attribute [local instance] GlobalTheory.NormLevelCompare._p2m_local_instance_c4b17eb576_15
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution :
    ∃ e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af,
      ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat := by
  choose e he using exists_local
  exact exists_adele_equiv_of_local primeCorr e he
end GlobalTheory.NormLevelCompare
