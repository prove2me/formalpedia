-- Prove2me | solution 2 for GroundTheory.PAdicHodge.gal_smul_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:43:07.124791+00:00
-- url     : https://prove2.me/submissions/4e40034b-286a-4606-b22d-6e96d7553814

import Mathlib
import Definitions.hex_e1.hex_ec.Def_GroundTheory_PAdicHodge_GaloisOnCp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open UniformSpace Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
theorem solution (σ : Gal(PadicAlgCl p/K)) (q : ℚ_[p]) :
    σ • algebraMap ℚ_[p] ℂ_[p] q = algebraMap ℚ_[p] ℂ_[p] q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
