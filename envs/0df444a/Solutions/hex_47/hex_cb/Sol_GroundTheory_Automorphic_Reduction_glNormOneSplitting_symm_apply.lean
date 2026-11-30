-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:59:34.395681+00:00
-- url     : https://prove2.me/submissions/a0edc2e7-350f-43db-8c13-75afd12c4654

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_36.hex_b2.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_GLnPowerSubgroups
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix MeasureTheory
open scoped NumberField.AdeleRing RestrictedProduct ENNReal
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution (hn : 0 < n) (p : normOneGL K n × {r : ℝ // 0 < r}) :
    (glNormOneSplitting (K := K) hn).symm p = (p.1 : AdelicGLn.AdelicGL K n) * centralSection K n p.2 := by
  rfl
end GroundTheory.Automorphic.Reduction
