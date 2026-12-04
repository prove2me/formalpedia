-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___adelicLift_of_holCoeff_7f7fbf3ad14e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:15:19.929558+00:00
-- url     : https://prove2.me/submissions/64f1cfe2-3936-4cd0-975a-bb08552c28d8

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Theorems.hex_7d.hex_d1.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___adelicLift_4a9a9939a1b9
import Theorems.hex_8d.hex_b7.Thm_GroundTheory_Automorphic_GL2Classical_isArchSmooth_adelicLift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (hhol : MDiff f)
    {B : HarishChandra.gl 2} (hB : gl2HolCoeff B = 0) :
    gl2ArchRep (UniversalEnvelopingAlgebra.ι ℂ B) ⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ =
      gl2WeightChar k B • ⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ := by
  apply Subtype.ext
  funext g
  rw [gl2ArchRep_ι_adelicLift hf hhol, hB, zero_mul, add_zero]
  rfl
end GroundTheory.Automorphic.GL2Classical
