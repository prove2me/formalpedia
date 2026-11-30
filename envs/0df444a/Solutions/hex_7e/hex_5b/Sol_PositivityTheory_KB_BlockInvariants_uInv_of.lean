-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.uInv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:22:04.339292+00:00
-- url     : https://prove2.me/submissions/10f765a5-47a0-498f-a851-a780993aad3c

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {q : ℕ} {ω : Form (HS L N) q} (hω : ∀ g, FInv ω g) : UInv (ω (one L N).1) := by
  unfold UInv
  intro u hu
  have h1 := hω u
  unfold FInv at h1
  have h2 := h1 _ (one L N).2
  rwa [hu] at h2
end PositivityTheory.KB.BlockInvariants
