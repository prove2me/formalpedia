-- Prove2me | solution 1 for GlobalTheory.T.formalGroupNatMulSeries_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:32.721211+00:00
-- url     : https://prove2.me/submissions/eb21fc4a-ede0-4804-a9cf-7d47a0cbbd74

import Mathlib
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_95.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesPropertiesStatement
import Theorems.hex_99.hex_98.Thm_GlobalTheory_ConvSer_nMul_props


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : FormalGroup R), (∀ n, PowerSeries.constantCoeff (nMul F n) = 0 ∧ PowerSeries.coeff 1 (nMul F n) = (n : R)) ∧ nMul F 1 = PowerSeries.X ∧ (∀ i j, MvPowerSeries.subst (![nMul F i, nMul F j] : Fin 2 → MvPowerSeries Unit R) F.toPowerSeries = nMul F (i + j)) ∧ (∀ i j, (nMul F i).subst (nMul F j) = nMul F (i * j)) ∧ (∀ (S : Type) [CommRing S] (φ : R →+* S) (n : ℕ), PowerSeries.map φ (nMul F n) = nMul (F.map φ) n) := by
  first | exact @GlobalTheory.ConvSer.nMul_props | exact GlobalTheory.ConvSer.nMul_props | (intros; apply GlobalTheory.ConvSer.nMul_props <;> assumption)
end _root_.GlobalTheory.T
