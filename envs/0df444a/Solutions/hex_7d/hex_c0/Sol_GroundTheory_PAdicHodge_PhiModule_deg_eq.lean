-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:18:19.597356+00:00
-- url     : https://prove2.me/submissions/fbb2d5aa-8ba6-4399-8f04-dd242ad590b0

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_11.hex_9d.Thm_GroundTheory_PAdicHodge_PhiModule_degIn_eq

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
theorem _root_.solution (b : Basis ι R M) (Φ : M →ₛₗ[φ] M) (h : IsPhiModule Φ) :
    deg v Φ = degIn v b Φ h := by
  classical
  rw [deg, dif_pos h]
  exact degIn_eq v _ _ Φ h
end GroundTheory.PAdicHodge.PhiModule
