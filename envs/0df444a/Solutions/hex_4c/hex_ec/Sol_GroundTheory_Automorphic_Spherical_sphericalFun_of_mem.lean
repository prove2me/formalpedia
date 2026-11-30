-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.sphericalFun_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:46:57.846617+00:00
-- url     : https://prove2.me/submissions/85b8f690-fe0e-42fc-a001-c31317b01624

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Automorphic_Spherical_sphericalFun_mul_right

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
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra Parabolic AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue'
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {χ : levi F n (id : Fin n → Fin n) →* ℂ} (hχ : IsUnramified χ)
    {k : GL (Fin n) F} (hk : k ∈ integralGL F n) : sphericalFun χ k = 1 := by
  rw [← one_mul k, sphericalFun_mul_right hχ 1 hk, sphericalFun_one hχ]
end GroundTheory.Automorphic.Spherical
