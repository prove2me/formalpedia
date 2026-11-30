-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.rowTB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:48:56.49223+00:00
-- url     : https://prove2.me/submissions/0976feed-0c8d-4a84-b149-e3cabc0997ef

import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
import Definitions.hex_ae.hex_97.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthEqKerAddRange
import Definitions.hex_cd.hex_60.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LengthMapQuotLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG Formalism.NG.IdempotentNormalFormsRhoFacts
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : StatRowTB := by
  intro O _ _ _ A T' G _ _ _ _ _ M _ _ _ _ _ r χ E e₁ δ ι _ D j Kc k0 Dw ℓ c cB deg Hc F hFH hc hH
    htor hlen
  refine ⟨Hc ⊓ divBy F ((ℓ : O) ^ c), le_inf hFH ?_, ?_, fun φ => ⟨hH φ, ?_⟩⟩
  · intro z hz
    show ((ℓ : O) ^ c) • z ∈ F
    exact F.smul_mem _ hz
  · exact hlen.trans (mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hc))
      (add_le_add le_rfl one_le_two))
  · show ((ℓ : O) ^ c) • (Submodule.mkQ _ (restrictCocycles1 (uRep O (M := M) r χ) Dw
        (colPsi (O := O) (M := M) r χ E e₁ δ D j Kc k0 φ)) :
        H1z (resRep (uRep O (M := M) r χ) Dw)) ∈ F
    refine htor (psiY r χ E e₁ δ D j Kc k0 φ) ?_ _ (fun g => rfl)
    intro g _ y
    show φ (Submodule.Quotient.mk (uElt r χ g • y, 0)) =
      uElt r χ g • φ (Submodule.Quotient.mk (y, 0))
    rw [← map_smul, ← Submodule.Quotient.mk_smul, Prod.smul_mk, smul_zero]
end Formalism.RepresentationBoundsCohomology.BR
