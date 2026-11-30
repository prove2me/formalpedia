-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichIso.toB_frob_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:19:37.419346+00:00
-- url     : https://prove2.me/submissions/91d8770c-13f4-4ca3-9c95-e990b7ce675b

import Mathlib
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichIso
variable {T}
variable (G : T.TeichIso)
variable (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichIso
theorem _root_.solution (h : ∀ x, G.ψ (F.φ x) = F.φ (G.ψ x)) (b : T.B) :
    G.toB (F.toB b) = F.toB (G.toB b) := by
  have : (G.toB : T.B →+* T.B).comp (F.toB : T.B →+* T.B) =
      (F.toB : T.B →+* T.B).comp (G.toB : T.B →+* T.B) :=
    IsLocalization.ringHom_ext (Submonoid.powers T.π) (RingHom.ext fun x => by
      simp [TeichIso.toB_algebraMap, TeichFrob.toB_algebraMap, h])
  exact congrArg (fun f : T.B →+* T.B => f b) this
end GroundTheory.PAdicHodge.TeichLift.TeichIso
