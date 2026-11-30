-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_digLe___mul_iff_50a9f3ed1ffc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:52:15.698001+00:00
-- url     : https://prove2.me/submissions/e003d5e1-5a48-4526-a491-b532c9768c1a

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Theorems.hex_1a.hex_e8.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_succ_f7b410ef729e
import Theorems.hex_17.hex_cc.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_red___ee117558e102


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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : Γ} {Θ : ℝ} (hΘ : 0 ≤ Θ) : T.DigLe (T.π * x) Θ ↔ T.DigLe x Θ := by
  constructor
  · intro h n; rw [← T.coeff_π_mul_succ]; exact h (n + 1)
  · intro h n
    cases n with
    | zero => rw [T.coeff_zero, map_mul, T.red_π, zero_mul, norm_zero]; exact hΘ
    | succ n => rw [T.coeff_π_mul_succ]; exact h n
end GroundTheory.PAdicHodge.TeichLift
