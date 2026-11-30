-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.norm_le_one_of_forall_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:43.207491+00:00
-- url     : https://prove2.me/submissions/96de1226-99df-49c9-a7b5-bdaf32e941f2

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif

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
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {a : L} {n : ℕ}
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ‖a‖ * ρ ^ n ≤ 1) : ‖a‖ ≤ 1 := by
  have ht : Tendsto (fun ρ : ℝ => ‖a‖ * ρ ^ n) (𝓝[<] 1) (𝓝 (‖a‖ * 1 ^ n)) :=
    ((continuous_const.mul (continuous_pow n)).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow, mul_one] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
  exact h ρ hρ.1 hρ.2
end GroundTheory.PAdicHodge.TeichLift
