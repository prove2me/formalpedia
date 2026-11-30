-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.deg_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:22:46.08105+00:00
-- url     : https://prove2.me/submissions/7e7c872a-1627-4a41-acc0-a25c2023a16e

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_25.hex_34.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_map
import Theorems.hex_dd.hex_3c.Thm_GroundTheory_PAdicHodge_PhiModule_isPhiModule_congr
import Theorems.hex_1e.hex_81.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_eq
import Theorems.hex_7d.hex_c0.Thm_GroundTheory_PAdicHodge_PhiModule_deg_eq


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
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution [Nontrivial R] (v : UnitOrd R φ) {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [Module.Free R M] [Module.Finite R M] [Module.Free R M₂] [Module.Finite R M₂]
    (e : M ≃ₗ[R] M₂) {Φ : M →ₛₗ[φ] M} {Φ₂ : M₂ →ₛₗ[φ] M₂} (he : ∀ x, e (Φ x) = Φ₂ (e x)) :
    deg v Φ₂ = deg v Φ := by
  classical
  let b := Module.Free.chooseBasis R M
  by_cases h : IsPhiModule Φ
  · have h₂ := (isPhiModule_congr e he).1 h
    rw [deg_eq v b Φ h, deg_eq v (b.map e) Φ₂ h₂, degIn, degIn]
    exact v.ord_unit_eq _ _ (by rw [phiMatrix_map b e he])
  · have h₂ : ¬ IsPhiModule Φ₂ := fun h₂ => h ((isPhiModule_congr e he).2 h₂)
    rw [deg, deg, dif_neg h, dif_neg h₂]
end GroundTheory.PAdicHodge.PhiModule
