-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_bezout_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:56:21.394336+00:00
-- url     : https://prove2.me/submissions/1d1f1d5f-0435-4569-a7d4-49d88e05e752

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Theorems.hex_dd.hex_0b.Thm_GroundTheory_PAdicHodge_TeichLift_exists_bezout_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (z : T.RobbaExt ρ0) (l : List T.Pt)
    (h : ∀ P ∈ l, ∃ hr : T.ptRad P.1 ≤ ρ0, T.ptEval P.2 hr z ≠ 0) :
    ∃ a b : T.RobbaExt ρ0, a * T.normProd ρ0 l + b * z = 1 := by
  induction l with
  | nil => exact ⟨1, 0, by rw [normProd_nil]; ring⟩
  | cons P l ih =>
    obtain ⟨hr, hP⟩ := h P List.mem_cons_self
    obtain ⟨a1, b1, h1⟩ := T.exists_bezout_pt P hr hP
    obtain ⟨a2, b2, h2⟩ := ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
    refine ⟨a1 * a2, b1 + b2 - b1 * b2 * z, ?_⟩
    rw [normProd_cons]
    linear_combination (a2 * T.normProd ρ0 l) * h1 + (1 - b1 * z) * h2
end GroundTheory.PAdicHodge.TeichLift
