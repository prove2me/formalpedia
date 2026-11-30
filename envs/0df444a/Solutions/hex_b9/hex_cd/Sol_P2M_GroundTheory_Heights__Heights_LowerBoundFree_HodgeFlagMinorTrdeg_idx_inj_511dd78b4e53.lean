-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_idx_inj_511dd78b4e53
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:03:22.100388+00:00
-- url     : https://prove2.me/submissions/f250bbbf-375c-4020-83fd-f2e2240e7f5d

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable (F : Type) [Field F] (Ψ : Type) {n j : ℕ} (h : j ≤ n)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution : Function.Injective (idx Ψ h) := by
  rintro (⟨τ, a, b, hb⟩ | ⟨τ, a, b, hb⟩) (⟨τ', a', b', hb'⟩ | ⟨τ', a', b', hb'⟩) e <;>
    simp only [idx, Sum.elim_inl, Sum.elim_inr, eA, eD, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at e
  · obtain ⟨h0, h1, h2⟩ := e
    subst h0
    have h1' : a = a' := Fin.ext h1
    subst h1'
    have h2' : b = b' := Fin.ext h2
    subst h2'
    rfl
  · obtain ⟨_, h1, _⟩ := e
    have := a.2
    omega
  · obtain ⟨_, h1, _⟩ := e
    have := a'.2
    omega
  · obtain ⟨h0, h1, h2⟩ := e
    subst h0
    have h1' : a = a' := Fin.ext (by omega)
    subst h1'
    have h2' : b = b' := Fin.ext (by omega)
    subst h2'
    rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
