-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.unrS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:50:49.822722+00:00
-- url     : https://prove2.me/submissions/7dfad60b-cb3e-4bb8-8b36-34c06adf055e

import Definitions.hex_74.hex_62.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_ImportsAlt
import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
import Theorems.hex_24.hex_8a.Thm_Formalism_RepresentationBoundsCohomology_BR_ycoc_eq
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
theorem _root_.solution : StatUnrS := by
  intro O _ A T' G _ _ _ _ M _ _ _ _ r χ E e₁ δ ι _ D j Kc k0 I hI φ
  have hy0 : ∀ g ∈ I, φ (yGen r χ E e₁ δ D j Kc k0 g) = 0 := by
    intro g hg
    obtain ⟨a, ha, hinj⟩ := hI g hg
    apply hinj
    rw [← map_smul, smul_yGen_eq_zero r χ E e₁ δ D j Kc k0 a g
      (by rw [ycoc_eq, mul_smul_comm, ha, smul_zero]), map_zero]
  refine ⟨hy0, ?_⟩
  apply LinearMap.mem_ker.mpr
  show Submodule.Quotient.mk (restrictCocycles1 (uRep O (M := M) r χ) I
      (colPsi (O := O) (M := M) r χ E e₁ δ D j Kc k0 φ)) =
    (0 : H1z (resRep (uRep O (M := M) r χ) I))
  rw [Submodule.Quotient.mk_eq_zero]
  have hz : restrictCocycles1 (uRep O (M := M) r χ) I (colPsi (O := O) (M := M) r χ E e₁ δ D j Kc k0 φ) = 0 := by
    apply Subtype.ext
    funext g
    show φ (yGen r χ E e₁ δ D j Kc k0 (g : G)) = 0
    exact hy0 g g.2
  rw [hz]
  exact Submodule.zero_mem _
end Formalism.RepresentationBoundsCohomology.BR
