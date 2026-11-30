-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.inverse_operator_from_injectivity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:43:42.981633+00:00
-- url     : https://prove2.me/submissions/5d2a2169-3970-45a8-be4a-c4fa607b7c3a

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
theorem _root_.solution : InverseOperatorFromInjectivity := by
  intro R _ Xm _ _ g z hinj hsur
  choose S hS using hsur
  have huniq : ∀ a b : Xm, g a - a = g b - b → a = b := by
    intro a b h
    have : g (a - b) = a - b := by
      rw [map_sub]
      have h' : g a - g b = a - b := by
        have := sub_eq_sub_iff_add_eq_add.1 h
        rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
      exact h'
    exact sub_eq_zero.1 (hinj _ this)
  refine ⟨{ toFun := S, map_add' := ?_, map_smul' := ?_ }, ?_, ?_⟩
  · intro a b
    apply huniq
    rw [← hS, map_add, smul_add, hS a, hS b]; abel
  · intro c a
    apply huniq
    rw [← hS, RingHom.id_apply, map_smul, ← smul_sub, ← hS a, smul_comm]
  · intro x; exact (hS x).symm
  · intro x
    apply huniq
    show g (S (g x - x)) - S (g x - x) = _
    rw [← hS, map_smul, smul_sub]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
