-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_isSymmetric_homogeneousComponent_cb6d720b2b09
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:40:49.961604+00:00
-- url     : https://prove2.me/submissions/ac33b658-87d0-4a27-b7c6-9cef23438ffb

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
theorem _root_.solution {σ R : Type*} [CommSemiring R] {G : MvPolynomial σ R}
    (hG : G.IsSymmetric) (c : ℕ) : (homogeneousComponent c G).IsSymmetric := by
  intro e
  ext d
  obtain ⟨d', rfl⟩ : ∃ d', d = d'.mapDomain e :=
    ⟨d.mapDomain e.symm, by rw [← Finsupp.mapDomain_comp]; simp⟩
  rw [coeff_rename_mapDomain _ e.injective, coeff_homogeneousComponent,
    coeff_homogeneousComponent, Finsupp.degree_mapDomain]
  conv_rhs => rw [← hG e, coeff_rename_mapDomain _ e.injective]
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
