-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.deg_eq_deg_restrict_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:02.917157+00:00
-- url     : https://prove2.me/submissions/cfe090c0-97b9-4c02-acd1-1e312dd4ae98

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_32.hex_60.Thm_GroundTheory_PAdicHodge_PhiModule_exists_det_eq_mul
import Theorems.hex_52.hex_69.Thm_GroundTheory_PAdicHodge_PhiModule_isPhiModule_restrict
import Theorems.hex_ad.hex_94.Thm_GroundTheory_PAdicHodge_PhiModule_isPhiModule_quot
import Theorems.hex_1e.hex_81.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_eq
import Theorems.hex_9a.hex_74.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_mul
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
variable [IsDomain R] [IsBezout R] [Module.Free R M] [Module.Finite R M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (v : UnitOrd R φ) {Φ : M →ₛₗ[φ] M}
    (hΦ : IsPhiModule Φ) {N : Submodule R M} (h : IsStable Φ N) [Module.IsTorsionFree R (M ⧸ N)]
    [Module.Free R N] [Module.Finite R N] [Module.Free R (M ⧸ N)] :
    deg v Φ = deg v (restrict Φ N h) + deg v (quot Φ N h) := by
  classical
  obtain ⟨b, hb⟩ := exists_det_eq_mul Φ N h
  have hN := isPhiModule_restrict hΦ h
  have hQ := isPhiModule_quot hΦ h
  rw [deg_eq v b Φ hΦ, deg_eq v (Module.Free.chooseBasis R N) _ hN,
    deg_eq v (Module.Free.chooseBasis R (M ⧸ N)) _ hQ, degIn, degIn, degIn,
    ← v.ord_unit_mul]
  exact v.ord_unit_eq _ _ hb
end GroundTheory.PAdicHodge.PhiModule
