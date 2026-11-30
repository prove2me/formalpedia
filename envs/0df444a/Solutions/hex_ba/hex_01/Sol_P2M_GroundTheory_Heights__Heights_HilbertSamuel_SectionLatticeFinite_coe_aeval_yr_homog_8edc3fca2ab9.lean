-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_coe_aeval_yr_homog_8edc3fca2ab9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:26.318134+00:00
-- url     : https://prove2.me/submissions/9c91f938-7d51-4d92-a62b-de388becffc3

import Mathlib
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Theorems.hex_ce.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_aeval_scale_b402d5d6bad5
import Theorems.hex_84.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_coe_aeval_yr_3d817f9babfe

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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionLatticeFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (c0 : ∀ k, ι k) (hc0 : ∀ k, y ⟨k, c0 k⟩ ≠ 0)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionLatticeFinite
theorem _root_.solution {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    ((aeval (yr y c0 hc0) g : fnField y) : Ω) = (∏ k, (y ⟨k, c0 k⟩)⁻¹ ^ d k) * aeval y g := by
  have h := aeval_scale hg (fun k => (y ⟨k, c0 k⟩)⁻¹) y
  have hf : (fun p : Σ k, ι k => (fun k => (y ⟨k, c0 k⟩)⁻¹) p.1 * y p) =
      fun p => y p / y ⟨p.1, c0 p.1⟩ := funext fun p => (div_eq_inv_mul _ _).symm
  rw [hf] at h
  rw [coe_aeval_yr, h]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionLatticeFinite
