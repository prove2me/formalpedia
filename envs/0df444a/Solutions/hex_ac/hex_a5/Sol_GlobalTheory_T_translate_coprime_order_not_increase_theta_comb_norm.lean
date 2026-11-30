-- Prove2me | solution 1 for GlobalTheory.T.translate_coprime_order_not_increase_theta_comb_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:05:18.807131+00:00
-- url     : https://prove2.me/submissions/087d8a6b-117f-45d6-93ff-a81cdf42766b

import Mathlib
import Definitions.hex_b1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TranslateCoprimeOrderNotIncreaseThetaCombNorm
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TranslateCoprimeOrderNotIncreaseThetaCombNormStatement
import Theorems.hex_de.hex_eb.Thm_GlobalTheory_MomOne_TranslNorm_translate_bd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d q : ℕ) [Fact q.Prime] (M : Mdl q) (ω : ℂ_[q]) (θ : ℂ → ℂ), d.Prime → d % 16 = 7 → Split d q → IsOK d M.L → M.MChart ω → IsTh d θ → ∀ (a m : ℕ) (c : Fin m → ℂ_[q]) (s : Fin m → ℂ) (t : ℂ) (B : ℝ), (∀ j, PrimeTo d q (s j)) → PrimeTo d q t → ¬ InOK d (t - 1 / 2) → Bd B (∑ j, C (c j) * hat M.ι (C ω * logS) (U1 d (s j) θ) ^ a) → Bd B (∑ j, C (c j) * hat M.ι (C ω * logS) (U1 d t (U1 d (s j) θ)) ^ a) := by
  first | exact @GlobalTheory.MomOne.TranslNorm.translate_bd | exact GlobalTheory.MomOne.TranslNorm.translate_bd | (intros; apply GlobalTheory.MomOne.TranslNorm.translate_bd <;> assumption)
end _root_.GlobalTheory.T
