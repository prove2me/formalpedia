-- Prove2me | solution 1 for GroundTheory.Automorphic.iwasawaDelta_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:59:04.943742+00:00
-- url     : https://prove2.me/submissions/aa54f763-e753-4ad2-9626-c9375583ee30

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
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

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
namespace GroundTheory.Automorphic
theorem _root_.solution {g h : GL n 𝕜} (hg : (g : Matrix n n 𝕜).IsUpperTriangular)
    (hh : (h : Matrix n n 𝕜).IsUpperTriangular) :
    iwasawaDelta (g * h) = iwasawaDelta g * iwasawaDelta h := by
  simp only [iwasawaDelta, ← Finset.prod_mul_distrib, ← mul_pow]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Units.val_mul, mul_apply_self_of_isUpperTriangular hg hh,
    mul_apply_self_of_isUpperTriangular hg hh, nnnorm_mul, nnnorm_mul, mul_div_mul_comm]
end GroundTheory.Automorphic
