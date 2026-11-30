-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_isC2AlongSheets_log_metric_bb867c2f4829
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:33:48.075245+00:00
-- url     : https://prove2.me/submissions/a9fe75b3-0b99-412c-8823-9c25e3980f6c

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
import Theorems.hex_c9.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_Geo_osgood
import Theorems.hex_95.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pot_contDiffAt
import Theorems.hex_f2.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sheet_analyticAt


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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
theorem _root_.solution {e : ℕ} (Q : Ideal (MRing ι))
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) {L : HermLine ι} (hL : IsSmoothHerm L) :
    IsC2AlongSheets Q Ψ fun z => Real.log (L.h z) := by
  intro y w γ hs
  have han : ∀ᶠ y' in 𝓝 y, AnalyticAt ℂ γ y' := (sheet_analyticAt osgood hs).eventually_analyticAt
  have hmc : ∀ᶠ y' in 𝓝 y, γ y' ∈ mcPts Q := hs.2.mono fun _ h => h.2.1
  exact (han.and hmc).mono fun y' h => pot_contDiffAt hL h.1 h.2.1
end GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
