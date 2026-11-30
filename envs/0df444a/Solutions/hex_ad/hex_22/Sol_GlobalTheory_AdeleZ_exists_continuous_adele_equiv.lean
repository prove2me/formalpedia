-- Prove2me | solution 1 for GlobalTheory.AdeleZ.exists_continuous_adele_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:26.299162+00:00
-- url     : https://prove2.me/submissions/de09360f-debc-4cd3-aad5-fb15c491e101

import Mathlib
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousFiniteAdeleEquivRatInt
import Theorems.hex_72.hex_f0.Thm_GlobalTheory_AdeleZ_exists_clocal
import Theorems.hex_66.hex_a0.Thm_GlobalTheory_AdeleZ_continuous_adeleMap
import Theorems.hex_70.hex_c4.Thm_GlobalTheory_AdeleZ_adeleAlgHom_eq
import Theorems.hex_cb.hex_28.Thm_GlobalTheory_AdeleZ_adeleAlgHom_injective
import Theorems.hex_74.hex_05.Thm_GlobalTheory_AdeleZ_adeleAlgHom_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.AdeleZ
open Rat.HeightOneSpectrum GlobalTheory.NormLevelCompare
attribute [local instance] GlobalTheory.AdeleZ._p2m_local_instance_6ac84f3d66_12
variable (e : ∀ w : HeightOneSpectrum ℤ, (primeCorr w).adicCompletion ℚ ≃A[ℚ] w.adicCompletion ℚ)
  (he : ∀ w x, e w x ∈ w.adicCompletionIntegers ℚ ↔ x ∈ (primeCorr w).adicCompletionIntegers ℚ)
omit e he
namespace GlobalTheory.AdeleZ
theorem _root_.solution :
    ∃ e : FiniteAdeleRing (𝓞 ℚ) ℚ ≃ₐ[ℚ] FiniteAdeleRing ℤ ℚ, Continuous e := by
  choose e he using exists_clocal
  refine ⟨AlgEquiv.ofBijective (adeleAlgHom e he)
    ⟨adeleAlgHom_injective e he, adeleAlgHom_surjective e he⟩, ?_⟩
  change Continuous (adeleAlgHom e he)
  rw [adeleAlgHom_eq]
  exact continuous_adeleMap e he
end GlobalTheory.AdeleZ
