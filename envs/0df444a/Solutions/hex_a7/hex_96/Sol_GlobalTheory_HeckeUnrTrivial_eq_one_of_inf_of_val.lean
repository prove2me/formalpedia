-- Prove2me | solution 1 for GlobalTheory.HeckeUnrTrivial.eq_one_of_inf_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:31:33.666712+00:00
-- url     : https://prove2.me/submissions/aeccfa79-b138-4eae-8da5-10c63ae44325

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
import Theorems.hex_f1.hex_8a.Thm_GlobalTheory_HeckeUnrTrivial_eq_one_of_val_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Classical
open scoped ContDiff
open Formalism.L2.Host (HChar)
open GlobalTheory GlobalTheory.HeckeUnrTrivial
namespace GlobalTheory.HeckeUnrTrivial
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (χ : HChar K), (∀ k : Kˣ, χ.inf k = 1) → (∀ v : HeightOneSpectrum (𝓞 K), χ.UnrAt v → χ.val v = 1) → χ = 1 :=
  fun _ _ _ χ _ h => eq_one_of_val_eq_one χ h
end GlobalTheory.HeckeUnrTrivial
