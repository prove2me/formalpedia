-- Prove2me | solution 1 for GroundTheory.Automorphic.isCompactOperator_hsTruncation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T00:08:42.544242+00:00
-- url     : https://prove2.me/submissions/d0c533cb-2d2a-4546-8f28-d33b65b65cd7

import Mathlib
import Definitions.hex_73.hex_38.Def_GroundTheory_AutomorphicForms_HilbertSchmidt
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Theorems.hex_5e.hex_ed.Thm_GroundTheory_Automorphic_isCompactOperator_innerSL_smulRight
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped ENNReal InnerProductSpace InnerProduct
open ContinuousLinearMap Filter Topology
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
omit [CompleteSpace H] [CompleteSpace K]
namespace GroundTheory.Automorphic
theorem _root_.solution {ι : Type*} (b : HilbertBasis ι 𝕜 H) (T : H →L[𝕜] K)
    (F : Finset ι) : IsCompactOperator (hsTruncation b T F) := by
  classical
  unfold hsTruncation
  induction F using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero
  | insert a F haF ih =>
    rw [Finset.sum_insert haF, FunLike.coe_add]
    exact (isCompactOperator_innerSL_smulRight _ _).add ih
end GroundTheory.Automorphic
