-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.deg_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:22:47.213882+00:00
-- url     : https://prove2.me/submissions/ba0c7958-051b-4481-9034-7230e575c12a

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_7d.hex_c0.Thm_GroundTheory_PAdicHodge_PhiModule_deg_eq
import Theorems.hex_10.hex_3f.Thm_GroundTheory_PAdicHodge_PhiModule_isPhiModule_iterate
import Theorems.hex_75.hex_9e.Thm_GroundTheory_PAdicHodge_PhiModule_degIn_iterate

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (v : UnitOrd R φ) [Nontrivial R]
variable [Module.Free R M] [Module.Finite R M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution {Φ : M →ₛₗ[φ] M} (h : IsPhiModule Φ)
    (d : ℕ) : deg (v.pow d) (iterate Φ d) = d * deg v Φ := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [deg_eq (v.pow d) b _ (isPhiModule_iterate h d), deg_eq v b _ h]
  exact degIn_iterate v b h (isPhiModule_iterate h) d
end GroundTheory.PAdicHodge.PhiModule
