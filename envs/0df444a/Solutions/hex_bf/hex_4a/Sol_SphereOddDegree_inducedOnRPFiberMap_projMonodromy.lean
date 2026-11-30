-- Prove2me | solution 1 for SphereOddDegree.inducedOnRPFiberMap_projMonodromy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:54:29.303708+00:00
-- url     : https://prove2.me/submissions/5ea09d24-59ca-46c3-97d0-001a71e038ea

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Theorems.hex_e0.hex_72.Thm_SphereOddDegree_projLiftPath_lifts
import Theorems.hex_8e.hex_23.Thm_SphereOddDegree_projLiftPath_zero
import Theorems.hex_12.hex_ba.Thm_SphereOddDegree_eq_projLiftPath
import Theorems.hex_00.hex_b2.Thm_SphereOddDegree_projMonodromyEquiv_apply
import Theorems.hex_bd.hex_f6.Thm_SphereOddDegree_projMonodromy_symm_apply_left
import Theorems.hex_ff.hex_39.Thm_SphereOddDegree_projMonodromy_symm_apply_right
import Theorems.hex_c3.hex_48.Thm_SphereOddDegree_projMonodromyHom_apply
import Theorems.hex_90.hex_41.Thm_SphereOddDegree_inducedOnRPFiberMap_coe
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_c4.hex_d6.Thm_SphereOddDegree_inducedOnRP_comm
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
attribute [local ext] SphereOddDegree.RP.hom_ext
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local simp] SphereOddDegree.proj_apply


attribute [local simp] SphereOddDegree.projLiftPath_zero
attribute [local simp] SphereOddDegree.projMonodromyEquiv_apply
attribute [local simp] SphereOddDegree.projMonodromy_symm_apply_left
attribute [local simp] SphereOddDegree.projMonodromy_symm_apply_right
attribute [local simp] SphereOddDegree.projMonodromyHom_apply
attribute [local simp] SphereOddDegree.inducedOnRPFiberMap_coe

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) {x y : RP n} (γ : Path.Homotopic.Quotient x y)
    (e : proj n ⁻¹' {x}) :
    inducedOnRPFiberMap n f hf (projMonodromy n γ e)
      = projMonodromy n (γ.map ⟨inducedOnRP f hf, (inducedOnRP f hf).continuous⟩)
          (inducedOnRPFiberMap n f hf e) := by
  induction γ using Quotient.inductionOn with
  | h γ_path =>
    rcases e with ⟨p, hp⟩
    apply Subtype.ext
    dsimp [inducedOnRPFiberMap, projMonodromy, IsCoveringMap.monodromy]
    have he : (γ_path : C(unitInterval, RP n)) 0 = proj n p := by
      show γ_path 0 = proj n p
      rw [γ_path.source, hp.symm]
    have he_f : (γ_path.map (inducedOnRP f hf).continuous : C(unitInterval, RP n)) 0 = proj n (f p) := by
      change inducedOnRP f hf (γ_path 0) = proj n (f p)
      rw [γ_path.source, ← hp, inducedOnRP_comm f hf]
    have h_lift : f.comp (projLiftPath n γ_path p he) = projLiftPath n (γ_path.map (inducedOnRP f hf).continuous) (f p) he_f := by
      apply eq_projLiftPath
      · ext t
        have h_proj : proj n (projLiftPath n γ_path p he t) = γ_path t :=
          congr_fun (projLiftPath_lifts n γ_path p he) t
        change proj n (f (projLiftPath n γ_path p he t)) = inducedOnRP f hf (γ_path t)
        rw [← inducedOnRP_comm f hf, h_proj]
      · simp [projLiftPath_zero]
    have h1 := congr_fun (congr_arg ContinuousMap.toFun h_lift) 1
    exact h1
end SphereOddDegree
