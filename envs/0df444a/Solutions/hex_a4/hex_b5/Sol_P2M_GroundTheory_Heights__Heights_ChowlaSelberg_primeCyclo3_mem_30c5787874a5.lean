-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_primeCyclo3_mem_30c5787874a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:49.998485+00:00
-- url     : https://prove2.me/submissions/e0811a90-82ba-42ff-8f69-1d42a226567d

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Definitions.hex_50.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantSurjective
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsWitness
import Theorems.hex_be.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_absNorm_primeCyclo3_8fc2390b02ce

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian Module IntermediateField
open scoped nonZeroDivisors Real UpperHalfPlane
noncomputable section
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution : primeCyclo3 ∈ (Ideal (𝓞 cyclo3))⁰ :=
  mem_nonZeroDivisors_of_ne_zero fun h ↦ by
    have := absNorm_primeCyclo3
    rw [h, Submodule.zero_eq_bot, Ideal.absNorm_bot] at this
    exact absurd this (by norm_num)
end GroundTheory.Heights₂.Heights.ChowlaSelberg
