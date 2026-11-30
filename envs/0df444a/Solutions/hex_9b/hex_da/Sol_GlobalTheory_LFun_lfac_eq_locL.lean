-- Prove2me | solution 1 for GlobalTheory.LFun.lfac_eq_locL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:39.357897+00:00
-- url     : https://prove2.me/submissions/852ff5de-a9bf-4b09-980e-d7d9fcbfa378

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_fb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationOfMemNotMemSq
import Theorems.hex_c7.hex_11.Thm_GlobalTheory_LFun_chiAt_eq_val
import Theorems.hex_e9.hex_a0.Thm_GlobalTheory_LFun_chiAt_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open EulerTie
variable {σ : E →ₐ[F] E}
namespace GlobalTheory.LFun
theorem _root_.solution (hσ : IsCMExt F E σ) (χ : (AE F E)ˣ →* Circle) (P : HeightOneSpectrum (𝓞 E)) (s : ℂ) :
    lfac σ χ P s = locL (charFam χ) P s := by
  unfold lfac locL charFam
  split_ifs with h
  · rw [chiAt_eq_val hσ h, eulerFac_singleton]; rfl
  · rw [chiAt_eq_zero hσ h, eulerFac_zero, zero_mul, sub_zero, inv_one]
end GlobalTheory.LFun
