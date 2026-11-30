-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_sectionValue_add_8a0856f783ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:50:30.305212+00:00
-- url     : https://prove2.me/submissions/0b557c10-6c1c-4e41-a10f-787faa476b32

import Mathlib
import Definitions.hex_a3.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSeparatedSmallCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_6e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPacking
import Definitions.hex_c2.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSeparatedSmallCount
import Theorems.hex_5a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_sectionValue_eq_667316b24e51
import Theorems.hex_30.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_exists_isSectionValue_b613f51c7706
import Theorems.hex_e4.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isSectionValue_add_57d0d8f6d5a7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
theorem _root_.solution {y : (Σ k, ι k) → Ω} {a : K → ℤ} {τ : ℕ} {s t : Ω} {z : (Σ k, ι k) → ℂ}
    (hs : s ∈ chartLat y a τ) (ht : t ∈ chartLat y a τ) (hz : z ∈ mcPts (mCoordIdeal y)) :
    sectionValue y a τ (s + t) z = sectionValue y a τ s z + sectionValue y a τ t z := by
  obtain ⟨v, hv⟩ := exists_isSectionValue hs hz
  obtain ⟨w, hw⟩ := exists_isSectionValue ht hz
  rw [sectionValue_eq hz hv, sectionValue_eq hz hw, sectionValue_eq hz (isSectionValue_add hv hw)]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
