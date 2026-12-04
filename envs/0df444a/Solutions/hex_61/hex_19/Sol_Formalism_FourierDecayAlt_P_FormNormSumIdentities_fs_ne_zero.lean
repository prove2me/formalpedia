-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.fs_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:46.234897+00:00
-- url     : https://prove2.me/submissions/b9b6e86d-9636-49d6-a20a-8f5488838cdd

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Theorems.hex_35.hex_1a.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_fs_eq
import Theorems.hex_91.hex_9b.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_fs_one_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution (r : ℕ) {g : ℝ} (hg : 0 < g) (b s : ℕ) {t : ℂ} (ht : t ≠ 0) : GermFibreKernels.fs r g b s t ≠ 0 := by
  rw [fs_eq]; exact mul_ne_zero (fs_one_ne r hg b s) ht
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
