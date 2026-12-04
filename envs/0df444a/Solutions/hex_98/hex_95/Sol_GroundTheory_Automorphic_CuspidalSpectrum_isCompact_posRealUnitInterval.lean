-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.isCompact_posRealUnitInterval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:16:16.744484+00:00
-- url     : https://prove2.me/submissions/bd649e51-5bd6-4a24-a3f1-bbea3c2b03c1

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_cc.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_preimage_expPos_posRealUnitInterval
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution : IsCompact posRealUnitInterval := by
  have h : posRealUnitInterval = expPosHomeomorph '' Icc (0 : ℝ) 1 := by
    rw [← preimage_expPos_posRealUnitInterval]
    exact (expPosHomeomorph.image_preimage _).symm
  rw [h]
  exact isCompact_Icc.image expPosHomeomorph.continuous
end GroundTheory.Automorphic.CuspidalSpectrum
