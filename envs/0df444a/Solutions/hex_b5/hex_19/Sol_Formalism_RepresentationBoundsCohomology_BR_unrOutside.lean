-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.unrOutside
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:48:29.636969+00:00
-- url     : https://prove2.me/submissions/00fc1d5d-71e9-463d-8600-9aa805453443

import Definitions.hex_74.hex_62.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_ImportsAlt
import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
import Theorems.hex_00.hex_94.Thm_Formalism_RepresentationBoundsCohomology_BR_smul_yGen_eq_zero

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
open Formalism.NG
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : StatUnrOutside := by
  intro O _ A T' G _ _ _ _ M _ _ _ _ r χ E e₁ δ ι _ D j Kc k0 I hI
  have hy : ∀ g ∈ I, ycoc r χ E g = 0 := by
    intro g hg
    obtain ⟨h1, h2⟩ := hI g hg
    show ((((χ g)⁻¹ : T'ˣ) : T') • r g - 1) * E = 0
    rw [h1, h2, inv_one, Units.val_one, one_smul, sub_self, zero_mul]
  refine ⟨hy, fun φ => ?_⟩
  apply LinearMap.mem_ker.mpr
  show Submodule.Quotient.mk (restrictCocycles1 (uRep O (M := M) r χ) I
      (colPsi (O := O) (M := M) r χ E e₁ δ D j Kc k0 φ)) =
    (0 : H1z (resRep (uRep O (M := M) r χ) I))
  rw [Submodule.Quotient.mk_eq_zero]
  have hz : restrictCocycles1 (uRep O (M := M) r χ) I (colPsi (O := O) (M := M) r χ E e₁ δ D j Kc k0 φ) = 0 := by
    apply Subtype.ext
    funext g
    show φ (yGen r χ E e₁ δ D j Kc k0 (g : G)) = 0
    have h0 := smul_yGen_eq_zero r χ E e₁ δ D j Kc k0 (1 : A) (g : G)
      (by rw [one_mul]; exact hy g g.2)
    rw [one_smul] at h0
    rw [h0, map_zero]
  rw [hz]
  exact Submodule.zero_mem _
end Formalism.RepresentationBoundsCohomology.BR
