-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.deg_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:48.980696+00:00
-- url     : https://prove2.me/submissions/e07de4a6-b285-4906-8b10-447f5d8d86db

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_1e.hex_81.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_eq
import Theorems.hex_9a.hex_74.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_mul
import Theorems.hex_7d.hex_c0.Thm_GroundTheory_PAdicHodge_PhiModule_deg_eq
import Theorems.hex_0d.hex_3c.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_smul
import Theorems.hex_98.hex_53.Thm_GroundTheory_PAdicHodge_PhiModule_isPhiModule_smul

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
theorem _root_.solution {Φ : M →ₛₗ[φ] M} (h : IsPhiModule Φ) (c : Rˣ) :
    deg v ((c : R) • Φ) = deg v Φ + Module.finrank R M * v.ord c := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [deg_eq v b _ (isPhiModule_smul h c), deg_eq v b _ h, degIn, degIn]
  have hA := (isPhiModule_iff_isUnit_det b Φ).1 h
  have e := v.ord_unit_eq ((isPhiModule_iff_isUnit_det b _).1 (isPhiModule_smul h c))
    ((c.isUnit.pow (Fintype.card (Module.Free.ChooseBasisIndex R M))).mul hA)
    (by rw [phiMatrix_smul, det_smul])
  rw [e, v.ord_unit_mul (c.isUnit.pow _) hA, Module.finrank_eq_card_chooseBasisIndex]
  have : v.ord (c.isUnit.pow (Fintype.card (Module.Free.ChooseBasisIndex R M))).unit =
      v.ord (c ^ Fintype.card (Module.Free.ChooseBasisIndex R M)) := by congr 1; ext; simp
  rw [this, v.map_pow]; ring
end GroundTheory.PAdicHodge.PhiModule
