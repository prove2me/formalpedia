-- Prove2me | solution 1 for GlobalTheory.Doubling.mem_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:07:00.941912+00:00
-- url     : https://prove2.me/submissions/d9e2787d-bb98-42c9-9ceb-46d4bb4bc8b8

import Mathlib
import Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled
import Theorems.hex_2d.hex_ba.Thm_GlobalTheory_Doubling_row_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}
namespace GlobalTheory.Doubling
theorem _root_.solution (c : E ≃+* E) (J : Matrix (Fin r) (Fin r) E) (S : Submodule E (Fin r → E))
    (v : Fin r → E) :
    v ∈ (⨅ x ∈ S, LinearMap.ker (Matrix.toLin' (Matrix.of fun (_ : Unit) j => ∑ i, c (x i) * J i j)))
      ↔ ∀ x ∈ S, (fun i => c (x i)) ⬝ᵥ J.mulVec v = 0 := by
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← row_apply c J x v]
  exact ⟨fun h => congrFun h (), fun h => funext fun u => by cases u; exact h⟩
end GlobalTheory.Doubling
