-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isZFinite_liftEquiv_of_mdifferentiable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:06:51.907632+00:00
-- url     : https://prove2.me/submissions/89347a85-6b82-438f-9d13-c01ea85f8c62

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Theorems.hex_36.hex_49.Thm_GroundTheory_Automorphic_GL2Classical_isZFinite_adelicLift
import Theorems.hex_8d.hex_b7.Thm_GroundTheory_Automorphic_GL2Classical_isArchSmooth_adelicLift
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_apply



set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : SlashInvariantForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hhol : MDiff (f : ℍ → ℂ)) :
    IsZFinite (⟨(liftEquiv N k f : AdelicGL ℚ 2 → ℂ), (liftEquiv_spec_of_mdifferentiable f hhol).2.1.1⟩ :
      archSmooth ℚ 2) := by
  have hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), (f : ℍ → ℂ) ∣[k] γ = f := fun γ hγ =>
    SlashInvariantForm.slash_action_eqn f γ hγ
  have e : (⟨(liftEquiv N k f : AdelicGL ℚ 2 → ℂ), (liftEquiv_spec_of_mdifferentiable f hhol).2.1.1⟩ :
      archSmooth ℚ 2) = ⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ :=
    Subtype.ext (liftEquiv_apply f)
  rw [e]
  exact isZFinite_adelicLift hf hhol
end GroundTheory.Automorphic.GL2Classical
