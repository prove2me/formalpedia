-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ChartSectionNotMem_coneMap_of_isMultiHomog_ebe03be0054c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:42:11.584762+00:00
-- url     : https://prove2.me/submissions/a22e43f9-630a-45f3-a592-b6ae97c7e721

import Mathlib
import Definitions.hex_53.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSection
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_34.hex_e9.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChart
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_92.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSectionNotMem
import Theorems.hex_de.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartSectionNotMem_aeval_C_mk_50295ae9d596
import Theorems.hex_58.hex_05.Thm_ReciprocityTheory_AnForm_R_aeval_smul_of_isMultiHomog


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Algebra
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar IsSectionOn mcPts segre)
open GroundTheory.Heights₂.Heights.Targets.ChartSectionNotMem
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Targets.ChartSectionNotMem
theorem _root_.solution (𝔮 : Ideal (MvPolynomial (Σ k, ι k) ℂ)) {f : MvPolynomial (Σ k, ι k) ℂ}
    {a : K → ℕ} (hf : ReciprocityTheory.AnForm.R.IsMultiHomog f a) :
    coneMap 𝔮 f = (∏ k, X k ^ a k) * C (Ideal.Quotient.mk 𝔮 f) := by
  have h := ReciprocityTheory.AnForm.R.aeval_smul_of_isMultiHomog hf
    (fun k => (X k : MvPolynomial K (MvPolynomial (Σ k, ι k) ℂ ⧸ 𝔮)))
    (fun q => C (Ideal.Quotient.mk 𝔮 (X q)))
  rw [aeval_C_mk] at h
  exact h
end GroundTheory.Heights₂.Heights.Targets.ChartSectionNotMem
