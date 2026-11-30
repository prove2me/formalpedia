-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.zPos_mem_weightSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:36:57.71518+00:00
-- url     : https://prove2.me/submissions/78d702ad-eb33-4bad-846f-751fd45b564a

import Mathlib
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Theorems.hex_43.hex_ab.Thm_GroundTheory_Automorphic_ArchWhittaker_zPos_mul_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {j : ℤ} {v : H} (hv : v ∈ weightSpace σ j) (s : ℝ) :
    σ (zPos s) v ∈ weightSpace σ j := by
  intro θ
  rw [← UnitaryRep.map_mul_apply, ← zPos_mul_comm, UnitaryRep.map_mul_apply, hv θ, map_smul]
end GroundTheory.Automorphic.ArchWhittaker
