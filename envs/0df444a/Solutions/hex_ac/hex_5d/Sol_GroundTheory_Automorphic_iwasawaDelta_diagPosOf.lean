-- Prove2me | solution 1 for GroundTheory.Automorphic.iwasawaDelta_diagPosOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:09:39.133514+00:00
-- url     : https://prove2.me/submissions/df8b8c2f-e504-4614-ba2c-d24cf5212feb

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply


attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
namespace GroundTheory.Automorphic
theorem _root_.solution (a : PosDiag n) :
    (iwasawaDelta (diagPosOf a : GL n 𝕜) : ℝ) =
      ∏ p : StrictUpperIndex n, (a.1 p.1.1 / a.1 p.1.2) ^ Module.finrank ℝ 𝕜 := by
  simp only [iwasawaDelta, coe_diagPosOf, diagonal_apply_eq, NNReal.coe_prod, NNReal.coe_pow,
    NNReal.coe_div, coe_nnnorm, RCLike.norm_ofReal]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [abs_of_pos (a.2 _), abs_of_pos (a.2 _)]
end GroundTheory.Automorphic
