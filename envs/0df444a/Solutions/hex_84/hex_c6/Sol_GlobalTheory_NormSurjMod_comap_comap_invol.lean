-- Prove2me | solution 1 for GlobalTheory.NormSurjMod.comap_comap_invol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:17.161662+00:00
-- url     : https://prove2.me/submissions/df6c07f9-3141-4baf-8bd3-09c6c352c941

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormSurjMod
variable {R : Type} [CommRing R]
namespace GlobalTheory.NormSurjMod
theorem _root_.solution (σ : R →+* R) (hσ : ∀ a, σ (σ a) = a) (P : Ideal R) :
    (P.comap σ).comap σ = P := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, hσ]
end GlobalTheory.NormSurjMod
