-- Prove2me | solution 1 for GroundTheory.Global.FiniteSubfield.restrictHom_mem_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:38.822667+00:00
-- url     : https://prove2.me/submissions/b176fdac-76b0-4f11-a281-86e1b1ade974

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
import Theorems.hex_eb.hex_fe.Thm_GroundTheory_Global_FiniteSubfield_comap_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.FiniteSubfield
variable (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] (hP : P ≠ ⊥)
variable {P}
namespace GroundTheory.Global.FiniteSubfield
theorem _root_.solution {F E : FiniteSubfield} [Fact (F ≤ E)]
    [(E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal] (g : F.1.fixingSubgroup)
    (hg : (g : ℚ̄ ≃ₐ[ℚ] ℚ̄) ∈ MulAction.stabilizer (ℚ̄ ≃ₐ[ℚ] ℚ̄) P) :
    restrictHom (E := E) g ∈ MulAction.stabilizer (E.1 ≃ₐ[F.1] E.1) (placeBelow P hP E).asIdeal := by
  rw [MulAction.mem_stabilizer_iff, placeBelow_asIdeal, ← comap_smul, MulAction.mem_stabilizer_iff.1 hg]
end GroundTheory.Global.FiniteSubfield
