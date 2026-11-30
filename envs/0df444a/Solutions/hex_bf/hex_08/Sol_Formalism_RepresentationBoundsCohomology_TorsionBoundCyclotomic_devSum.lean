-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.devSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:58:14.74004+00:00
-- url     : https://prove2.me/submissions/eb4d2b4d-5a47-4b01-b263-e0974056ff91

import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Definitions.hex_11.hex_5b.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_DevTorsion
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity
import Theorems.hex_f2.hex_47.Thm_Formalism_GaloisCohomology_devTorsion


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
theorem _root_.solution : StatDevSum := by
  intro ℓ _ H Gr _ _ _ _ f p c h0 hex hker hGr n
  induction n with
  | zero => intro x _; rw [h0 x, smul_zero]
  | succ n ih =>
    intro x hx
    rw [Finset.sum_range_succ, add_comm (∑ k ∈ Finset.range n, c k) (c n)]
    exact Formalism.GaloisCohomology.devTorsion ℤ_[ℓ] (Gr n) (H (n + 1)) (H n) (f n) (p n) (ℓ : ℤ_[ℓ]) (c n) _
      (hex n) (hker n) (hGr n) ih x hx
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
