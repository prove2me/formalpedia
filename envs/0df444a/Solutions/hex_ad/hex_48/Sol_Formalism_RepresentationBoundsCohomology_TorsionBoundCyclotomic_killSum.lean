-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.killSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:45:26.90496+00:00
-- url     : https://prove2.me/submissions/f2ac6103-aad8-48d3-8db7-95cf2bda2d07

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
theorem _root_.solution : StatKillSum := by
  intro ℓ _ H Gr _ _ _ _ f p c n h0
  induction n with
  | zero => intro _ _ x; rw [h0 x, smul_zero]
  | succ n ih =>
    intro hex hGr x
    have h1 : p n (((ℓ : ℤ_[ℓ]) ^ (∑ k ∈ Finset.range n, c k)) • x) = 0 := by
      rw [map_smul]
      exact ih (fun k hk => hex k (by omega)) (fun k hk => hGr k (by omega)) _
    obtain ⟨y, hy⟩ := (hex n (by omega) _).1 h1
    rw [Finset.sum_range_succ, add_comm (∑ k ∈ Finset.range n, c k) (c n), pow_add, mul_smul, ← hy,
      ← map_smul, hGr n (by omega) y, map_zero]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
