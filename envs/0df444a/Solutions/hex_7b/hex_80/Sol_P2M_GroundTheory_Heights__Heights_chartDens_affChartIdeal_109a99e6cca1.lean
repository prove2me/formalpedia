-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_chartDens_affChartIdeal_109a99e6cca1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:44:57.900874+00:00
-- url     : https://prove2.me/submissions/c0168613-bd4e-4115-9db1-ea047fe83331

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
import Theorems.hex_82.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_sheetSum_affChartIdeal_5eebbc66fe38
import Theorems.hex_11.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_maDens_consOne_6a167f187dda

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {e : ℕ} (y : Fin e → ℂ) :
    chartDens (affChartIdeal e) (tailProj e) (fun _ => 1)
      (fun _ x => Real.log ((HermNorm.std (e + 1)).dualNorm x)) y = fsChartDens e y := by
  unfold chartDens
  rw [sheetSum_affChartIdeal _ y fun s hs => by rw [maDens_consOne y s hs,
    maDens_consOne y _ (EventuallyEq.refl _ _)]]
  rw [one_mul, maDens_consOne y _ (EventuallyEq.refl _ _)]
end GroundTheory.Heights₂.Heights
