-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_mul_70cdbf5fe58f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:19:39.863189+00:00
-- url     : https://prove2.me/submissions/4c480833-23b2-48e5-ac26-7921f46a3cc9

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A)
variable {I}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution {m n : ℕ} {x y : A} (hx : x ∈ I ^ m) (hy : y ∈ I ^ n) :
    cls I m x * cls I n y = cls I (m + n) (x * y) := by
  rw [cls_of_mem hx, cls_of_mem hy, cls_of_mem (by rw [pow_add]; exact Ideal.mul_mem_mul hx hy), ← map_mul]
  congr 1
  apply Subtype.ext
  simp [monomial_mul_monomial]
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
