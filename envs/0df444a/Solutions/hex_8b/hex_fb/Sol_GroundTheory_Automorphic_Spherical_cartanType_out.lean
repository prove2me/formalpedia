-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.cartanType_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:28:41.599136+00:00
-- url     : https://prove2.me/submissions/482ba269-bf18-415e-8ae2-68b276b6446a

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_07.hex_75.Thm_GroundTheory_Automorphic_Spherical_cartanType_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (g : GL (Fin n) F) :
    cartanType F n (QuotientGroup.mk g : GL (Fin n) F ⧸ integralGL F n).out = cartanType F n g := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (integralGL F n) g
  rw [hk, cartanType_mul_right _ k.2]
end GroundTheory.Automorphic.Spherical
