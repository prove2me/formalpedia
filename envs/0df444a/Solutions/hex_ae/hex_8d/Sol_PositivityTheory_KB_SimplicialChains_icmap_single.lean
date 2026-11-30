-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.icmap_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:20:13.758427+00:00
-- url     : https://prove2.me/submissions/7d63e2c2-f498-4f0b-b5b6-0f218503b710

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution {H : Type} [Group H] (f : G →* H) (m : ℕ) (x : Fin m → G) (r : ℝ) :
    icmap f m (Finsupp.single x r) = Finsupp.single (fun i => f (x i)) r := by
  simp [icmap]
end PositivityTheory.KB.SimplicialChains
