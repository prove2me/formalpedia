-- Prove2me | solution 1 for GlobalTheory.GLq.StdRes.isUnit_tl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:24:58.812123+00:00
-- url     : https://prove2.me/submissions/c8963374-d6f1-4030-bfe6-d59710b11c18

import Mathlib
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_bc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecomp
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocity
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleHarishChandraOfStdTraceNeZero
import Theorems.hex_ad.hex_dd.Thm_Formalism_DivisionValues_RationalHermitianForm_det_ne_zero
import Theorems.hex_43.hex_9c.Thm_GlobalTheory_GLq_LabelDet_det_inPar
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_7d.hex_4a.Thm_GlobalTheory_RiemannRel_det_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.StdRes
open GlobalTheory.GLq GlobalTheory.LevelType Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.GLq.StdRes
theorem _root_.solution (a c : ℕ) (x : Gn p (a + 1 + c)) (h1 : InPar (a + 1) (x : Mt p (a + 1 + c)))
    (h2 : br (a + 1) c (x : Mt p (a + 1 + c)) = 1) : IsUnit (tl (a + 1) (x : Mt p (a + 1 + c))) := by
  have := LabelDet.det_inPar (a + 1) c (x : Mt p (a + 1 + c)) h1
  rw [h2, Matrix.det_one, mul_one] at this
  exact (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (this ▸ x.det_ne_zero))
end GlobalTheory.GLq.StdRes
