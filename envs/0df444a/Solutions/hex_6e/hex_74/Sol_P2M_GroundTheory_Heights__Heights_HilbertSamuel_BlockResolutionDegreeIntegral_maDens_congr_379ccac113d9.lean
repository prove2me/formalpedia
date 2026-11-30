-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_maDens_congr_379ccac113d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:24:17.27775+00:00
-- url     : https://prove2.me/submissions/03b9870a-ff99-4c9f-bf90-b1f96017c4ad

import Mathlib
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_81.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionDegreeIntegral
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Definitions.hex_89.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionDegreeIntegral
import Theorems.hex_53.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_hessC_congr_c5b4a3c85186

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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionDegreeIntegral
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionDegreeIntegral
theorem _root_.solution {n : ℕ} {φ ψ : Fin n → (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} (h : ∀ i, φ i =ᶠ[𝓝 z] ψ i) :
    ReciprocityTheory.AnForm.maDens φ z = ReciprocityTheory.AnForm.maDens ψ z := by
  have hH : (fun k => ReciprocityTheory.AnForm.hessC (φ k) z) = fun k => ReciprocityTheory.AnForm.hessC (ψ k) z :=
    funext fun k => hessC_congr (h k)
  unfold ReciprocityTheory.AnForm.maDens
  rw [hH]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionDegreeIntegral
