-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.monoB_mem_Econ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:16:55.910083+00:00
-- url     : https://prove2.me/submissions/2d198a66-9a10-4a7c-8ca6-bca79b2a71bf

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Theorems.hex_a1.hex_49.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_monoB
import Theorems.hex_f3.hex_2d.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Econ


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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (i : ℤ) (a : L) (ρ : Set.Ioo (0 : ℝ) 1) : T.monoB i a ∈ T.Econ ρ := by
  rw [mem_Econ, coeffB_monoB]; exact convergesAt_pi_single _ _ _
end GroundTheory.PAdicHodge.TeichLift
