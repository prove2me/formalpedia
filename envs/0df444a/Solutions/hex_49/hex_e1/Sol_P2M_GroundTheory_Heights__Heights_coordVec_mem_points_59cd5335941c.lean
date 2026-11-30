-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_coordVec_mem_points_59cd5335941c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:42:40.848298+00:00
-- url     : https://prove2.me/submissions/2a6c6693-daa2-4bec-b7ef-b27cbbb244f5

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
import Theorems.hex_7c.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_evalCone_map_d62ae25f8d4a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
omit [Fintype ι]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {P : ArithVariety n} {x : Cone n (AlgebraicClosure ℚ)}
    (hx : x ∈ P.points (AlgebraicClosure ℚ)) : coordVec x ∈ P.points (coordField x) := by
  have hval : ∀ f, (coordField x).val.toRingHom (evalCone (coordVec x) f) = evalCone x f :=
    fun f ↦ (evalCone_map (coordField x).val.toRingHom (coordVec x) f).symm
  refine ⟨fun k h ↦ hx.1 k ?_, fun f hf ↦ ?_⟩
  · funext i
    have : coordVec x k i = 0 := congrFun h i
    exact congrArg Subtype.val this
  · apply (coordField x).val.toRingHom.injective
    rw [hval, map_zero]
    exact hx.2 f hf
end GroundTheory.Heights₂.Heights
