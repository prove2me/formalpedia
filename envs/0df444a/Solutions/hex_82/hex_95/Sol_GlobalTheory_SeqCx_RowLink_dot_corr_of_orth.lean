-- Prove2me | solution 1 for GlobalTheory.SeqCx.RowLink.dot_corr_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:29:59.071855+00:00
-- url     : https://prove2.me/submissions/3d50c426-a2f5-4cd9-aed0-17795ff1bba6

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_53.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsSplitSeqLinkInOrthogonalEqLinkIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.RowLink
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.SeqCx.RowLink
theorem _root_.solution (γ : List ((Fin N → R) × (Fin N → R))) (u v : Fin N → R)
    (hu : ∀ z ∈ γ, u ⬝ᵥ z.1 = 0) : u ⬝ᵥ corr γ v = u ⬝ᵥ v := by
  unfold corr
  rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_zero, sub_zero]
  intro i _
  rw [dotProduct_smul, hu _ (List.get_mem γ i), smul_zero]
end GlobalTheory.SeqCx.RowLink
