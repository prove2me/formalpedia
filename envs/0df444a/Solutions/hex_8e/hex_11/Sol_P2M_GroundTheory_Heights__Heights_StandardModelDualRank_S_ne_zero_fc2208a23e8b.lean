-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StandardModelDualRank_S_ne_zero_fc2208a23e8b
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T05:42:55.857005+00:00
-- url     : https://prove2.me/submissions/ca6c425f-c04c-4439-aab1-6fa254e2377f

import Mathlib
import Definitions.hex_24.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_DualStdModelField
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_b4.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StandardModelDualRank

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField DualArithmeticVariety
noncomputable section
open GroundTheory.Heights₂.Heights.StandardModelDualRank
variable {K : Type} [Field K] {i : ℕ}
variable [NumberField K]
variable {T : Type}
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights.StandardModelDualRank
theorem _root_.solution : dualStdModelS K i ≠ 0 := by
  rw [dualStdModelS]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial Unit (MvPolynomial Unit (ProjField K i)))
    (dualStdModelField K i))).mpr (by simp [X_ne_zero])
end GroundTheory.Heights₂.Heights.StandardModelDualRank
