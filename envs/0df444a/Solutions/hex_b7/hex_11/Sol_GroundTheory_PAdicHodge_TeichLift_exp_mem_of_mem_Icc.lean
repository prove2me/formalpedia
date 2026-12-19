-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exp_mem_of_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:07:57.98593+00:00
-- url     : https://prove2.me/submissions/e4a7dc4a-7943-4fc1-b07a-31319f0c5aaf

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero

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
theorem _root_.solution {t : ℝ} (ht : t ∈ Set.Icc (Real.log σ0) (Real.log ρ0)) :
    Real.exp t ∈ Set.Icc (σ0 : ℝ) ρ0 := by
  constructor
  · rw [← Real.exp_log σ0.2.1]; exact Real.exp_le_exp.2 ht.1
  · rw [← Real.exp_log ρ0.2.1]; exact Real.exp_le_exp.2 ht.2
end GroundTheory.PAdicHodge.TeichLift
