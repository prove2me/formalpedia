-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:45:31.363211+00:00
-- url     : https://prove2.me/submissions/cfdc65a4-8449-4f39-949c-96f70b812e7f

import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Definitions.hex_11.hex_5b.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_DevTorsion
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatReindex := by
  intro ℓ m U a n
  unfold cM
  symm
  apply Finset.sum_bij (fun (k : ℕ) _ => a + (k : ℤ))
  · intro k hk
    have := Finset.mem_range.1 hk
    rw [Finset.mem_Ico]; omega
  · intro k1 _ k2 _ h
    simpa using h
  · intro b hb
    rw [Finset.mem_Ico] at hb
    refine ⟨(b - a).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega
  · intro k _; rfl
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
