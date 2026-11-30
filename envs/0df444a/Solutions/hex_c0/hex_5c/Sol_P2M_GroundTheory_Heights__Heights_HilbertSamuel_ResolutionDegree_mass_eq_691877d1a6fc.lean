-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mass_eq_691877d1a6fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:44:19.832231+00:00
-- url     : https://prove2.me/submissions/9af57d65-2f28-4727-8cb2-9c53b63f0d2c

import Mathlib
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFSMass
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_cf.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionDegree
import Theorems.hex_c7.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_smooth_logRatio_resPt_f4938199f99e
import Theorems.hex_71.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mInt_resPot_eq_6d72d01afb6b
import Theorems.hex_34.hex_94.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isPotential_resPot_e2d0b2970065
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionDegree
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionDegree
theorem _root_.solution (d : HSMDatum D Ω κ) {m₀ m₁ : ConeMetric ℂ (Ix κ)} (h₀ : IsSmoothMetric m₀)
    (h₁ : IsSmoothMetric m₁) :
    mInt d.R.A (fun _ => resPot d m₁) (fun _ => 1) = mInt d.R.A (fun _ => resPot d m₀) (fun _ => 1) := by
  rw [mInt_resPot_eq d (m₀ := m₀)]
  exact massIndep d.R.A (fun _ => resPot d m₀) (fun _ y => logRatio m₀ m₁ (resPt d y))
    (fun _ => isPotential_resPot d h₀) (fun _ => smooth_logRatio_resPt d h₀ h₁)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionDegree
