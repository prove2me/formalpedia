-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.degIn_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:16:10.195901+00:00
-- url     : https://prove2.me/submissions/46afbce7-ee7d-47f8-a9e9-e0f0f7e9f6ba

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_1e.hex_81.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_eq
import Theorems.hex_9a.hex_74.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_mul
import Theorems.hex_ef.hex_bd.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_phi
import Theorems.hex_67.hex_52.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_iterate_zero
import Theorems.hex_e9.hex_a7.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_iterate_succ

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
theorem _root_.solution (b : Basis ι R M) {Φ : M →ₛₗ[φ] M} (h : IsPhiModule Φ)
    (h' : ∀ d, IsPhiModule (iterate Φ d)) (d : ℕ) :
    degIn (v.pow d) b (iterate Φ d) (h' d) = d * degIn v b Φ h := by
  induction d with
  | zero =>
    simp only [degIn, CharP.cast_eq_zero, zero_mul]
    have := v.ord_unit_eq ((isPhiModule_iff_isUnit_det b _).1 (h' 0)) isUnit_one
      (by rw [phiMatrix_iterate_zero, det_one])
    rw [show (v.pow 0).ord = v.ord from rfl, this]
    have e : (isUnit_one : IsUnit (1 : R)).unit = 1 := by ext; simp
    rw [e, v.map_one]
  | succ d ih =>
    have hA := (isPhiModule_iff_isUnit_det b Φ).1 h
    have hd := (isPhiModule_iff_isUnit_det b _).1 (h' d)
    have key := v.ord_unit_eq ((isPhiModule_iff_isUnit_det b _).1 (h' (d + 1))) (hA.mul (hd.map φ))
      (by rw [phiMatrix_iterate_succ, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det])
    simp only [degIn] at ih ⊢
    rw [show (v.pow (d + 1)).ord = v.ord from rfl, key, v.ord_unit_mul hA (hd.map φ),
      v.ord_unit_phi hd]
    rw [show (v.pow d).ord = v.ord from rfl] at ih
    rw [ih]; push_cast; ring
end GroundTheory.PAdicHodge.PhiModule
