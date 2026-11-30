-- Prove2me | solution 1 for GlobalTheory.NB.LT.EEBasic.saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:54:13.414687+00:00
-- url     : https://prove2.me/submissions/ef616a98-8977-4a4e-8669-8bc665e81ec9

import Mathlib
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_c2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfDvdXPowMul
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_NB_LT_EEBasic_pow_dvd_of_pow_dvd
import Theorems.hex_02.hex_55.Thm_GlobalTheory_NB_LT_EEBasic_C_dvd_of_dvd_away
import Theorems.hex_2b.hex_26.Thm_GlobalTheory_NB_LT_EEBasic_algebraMap_EE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.NB.LT
open GlobalTheory GlobalTheory.NB GlobalTheory.NB.LT GlobalTheory.NB.LT.EEBasic
variable {O : Type} [CommRing O]
namespace GlobalTheory.NB.LT.EEBasic
theorem _root_.solution (l : ℕ) (a : O⟦X⟧) (k : ℕ)
    (h : (l : EE O l) ^ k ∣ algebraMap O⟦X⟧ (EE O l) a) : (l : O⟦X⟧) ^ k ∣ a := by
  rw [algebraMap_EE, ← map_natCast (algebraMap (Localization.Away (X : O⟦X⟧)) (EE O l)) l] at h
  have h2 := pow_dvd_of_pow_dvd _ k _ h
  have e : (l : O⟦X⟧) ^ k = C ((l : O) ^ k) := by rw [map_pow, map_natCast]
  rw [e]
  apply C_dvd_of_dvd_away
  rwa [← e, map_pow, map_natCast]
end GlobalTheory.NB.LT.EEBasic
