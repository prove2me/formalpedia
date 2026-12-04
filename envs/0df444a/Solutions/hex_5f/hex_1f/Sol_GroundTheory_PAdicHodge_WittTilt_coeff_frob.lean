-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.coeff_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:05:50.953023+00:00
-- url     : https://prove2.me/submissions/4377837b-fc4c-4805-89c2-d55de5e93bdf

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_24.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_eq_of_mem
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (x : WittVector p K♭) (n : ℕ) :
    (teichLift K p).coeff ((frob K p).φ x) n = (teichLift K p).coeff x n ^ p := by
  set T := teichLift K p
  set F := frob K p
  have hred : ∀ y, T.red (F.φ.toRingHom y) = frobenius K♭ p (T.red y) := fun y => by
    rw [frobenius_def]
    have := F.red_φ y
    rw [frob_a, pow_one] at this
    exact this
  have hπ : F.φ.toRingHom T.π = T.π * 1 := F.φ_π
  have h1 := T.map_partialSum F.φ.toRingHom (frobenius K♭ p) hred hπ x (n + 1)
  have h2 := T.map_sub_map_partialSum_mem F.φ.toRingHom hπ x (n + 1)
  refine (T.coeff_eq_of_mem (a := fun m => frobenius K♭ p (T.coeff x m)) ?_ n le_rfl).trans
    (by rw [frobenius_def])
  have e : T.finSum (fun m => frobenius K♭ p (T.coeff x m)) (n + 1) =
      F.φ.toRingHom (T.partialSum x (n + 1)) := by
    rw [h1]; simp [TeichLift.finSum]
  rw [e]; exact h2
end GroundTheory.PAdicHodge.WittTilt
