-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isSectionValue_unique_8766e3f7184f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:31:32.293326+00:00
-- url     : https://prove2.me/submissions/5717dc06-bcb2-4fed-9577-04fc484aa795

import Mathlib
import Definitions.hex_a3.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSeparatedSmallCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_6e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPacking
import Definitions.hex_c2.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSeparatedSmallCount
import Theorems.hex_b7.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_eval_cross_02ad76694990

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
theorem _root_.solution {y : (Σ k, ι k) → Ω} {a : K → ℤ} {τ : ℕ} {s : Ω} {z : (Σ k, ι k) → ℂ} {v w : ℂ}
    (hz : z ∈ mcPts (mCoordIdeal y)) (hv : IsSectionValue y a τ s z v) (hw : IsSectionValue y a τ s z w) :
    v = w := by
  obtain ⟨dg, dh, g, h, hg, hh, hd, he, hz0, rfl⟩ := hv
  obtain ⟨dg', dh', g', h', hg', hh', hd', he', hz0', rfl⟩ := hw
  rw [div_eq_div_iff hz0 hz0']
  exact eval_cross hg hh hg' hh' hd hd' he he' hz
end GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
