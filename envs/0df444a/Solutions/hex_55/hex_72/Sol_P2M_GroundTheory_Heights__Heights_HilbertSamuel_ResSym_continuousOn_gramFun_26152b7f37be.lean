-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuousOn_gramFun_26152b7f37be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:20:42.221584+00:00
-- url     : https://prove2.me/submissions/e60f671c-4855-4427-ad11-537cac92d733

import Mathlib
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Theorems.hex_33.hex_6b.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_continuousOn_rho
import Theorems.hex_6d.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_continuous_secFun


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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.AnForm.M
open scoped ENNReal ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
theorem _root_.solution {m : ConeMetric ℂ (Ix κ)} (hm : IsSmoothMetric m) (n : ℕ)
    (b b' : MvPolynomial (Ix κ) ℚ) :
    ContinuousOn (fun z => starRingEnd ℂ (secFun b z) * secFun b' z * (wgt m n z : ℂ)) {0}ᶜ := by
  have hρ : ContinuousOn m.ρ {0}ᶜ := continuousOn_rho hm
  refine (((continuous_secFun _).continuousOn.star).mul (continuous_secFun _).continuousOn).mul
    (Complex.continuous_ofReal.comp_continuousOn ((hρ.pow _).inv₀ fun z hz => ?_))
  exact pow_ne_zero _ (m.pos z hz).ne'
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
