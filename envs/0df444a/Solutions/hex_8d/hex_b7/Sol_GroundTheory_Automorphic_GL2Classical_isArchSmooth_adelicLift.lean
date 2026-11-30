-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isArchSmooth_adelicLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:18:51.961663+00:00
-- url     : https://prove2.me/submissions/84edbf88-1c6f-4c0d-aff9-849dee2c6e90

import Mathlib
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Theorems.hex_a3.hex_dc.Thm_GroundTheory_Automorphic_GL2Classical_infEmb_eq_realEmb
import Theorems.hex_0d.hex_64.Thm_GroundTheory_Automorphic_GL2Classical_det_archToReal_expG_pos
import Theorems.hex_bf.hex_df.Thm_GroundTheory_Automorphic_GL2Classical_archLift_eq_entryLift
import Theorems.hex_c0.hex_3e.Thm_GroundTheory_Automorphic_GL2Classical_contDiffAt_entryLift
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_35.hex_b9.Thm_GroundTheory_Automorphic_GL2Classical_realEmb_mul_finEmb_comm
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (hhol : MDiff f) :
    IsArchSmooth (adelicLift N k f) := by
  intro g
  rw [(isExpLieAlgebra ℚ 2).isSmoothFun_iff]
  intro x
  set g' := g * infEmb ℚ 2 x
  obtain ⟨hpos, γ, u, hu, hg'⟩ := decompGL_spec N g'
  set h := decompGL N g'
  set P : archLie ℚ 2 → (Fin 2 → Fin 2 → ℝ) := fun Y i j =>
    ∑ a, (h : Matrix (Fin 2) (Fin 2) ℝ) i a * archLin (NormedSpace.exp ((Y : ArchMatrix ℚ 2))) a j
  have hP : ContDiff ℝ ∞ P := by
    have hE : ContDiff ℝ ∞ (fun Y : archLie ℚ 2 => archLin (NormedSpace.exp ((Y : ArchMatrix ℚ 2)))) :=
      archLin.contDiff.comp ((contDiff_exp ℝ (ArchMatrix ℚ 2)).comp (archLie ℚ 2).subtypeL.contDiff)
    refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    exact ContDiff.sum fun a _ => contDiff_const.mul
      ((contDiff_apply_apply ℝ ℝ a j).comp hE)
  have hPval : ∀ Y : archLie ℚ 2, P Y =
      ((h * archToReal ((isExpLieAlgebra ℚ 2).expG Y) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro Y
    funext i j
    rw [Units.val_mul, Matrix.mul_apply]
    rfl
  have hdet : ∀ Y : archLie ℚ 2, 0 < (h * archToReal ((isExpLieAlgebra ℚ 2).expG Y)).det.val := by
    intro Y
    rw [map_mul, Units.val_mul]
    exact mul_pos hpos (det_archToReal_expG_pos Y)
  have hval : ∀ Y : archLie ℚ 2,
      archSlice (adelicLift N k f) g (x * (isExpLieAlgebra ℚ 2).expG Y) =
        entryLift k (f ∘ ofComplex) (P Y) := by
    intro Y
    rw [archSlice_apply, map_mul, ← mul_assoc, show g * infEmb ℚ 2 x = g' from rfl, hg',
      infEmb_eq_realEmb, mul_assoc _ _ (realEmb _),
      ← realEmb_mul_finEmb_comm, ← mul_assoc, mul_assoc (diagonal ℚ 2 γ), ← map_mul,
      adelicLift_apply hf γ (hdet Y) hu, archLift_eq_entryLift k f (hdet Y), hPval]
  have hF : DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im} := mdifferentiable_iff.1 hhol
  rw [show (fun Y : archLie ℚ 2 => archSlice (adelicLift N k f) g (x * (isExpLieAlgebra ℚ 2).expG Y)) =
      entryLift k (f ∘ ofComplex) ∘ P from funext hval]
  refine contDiff_iff_contDiffAt.2 fun Y => (contDiffAt_entryLift k hF ?_).comp Y hP.contDiffAt
  have := hdet Y
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, ← hPval] at this
  exact this
end GroundTheory.Automorphic.GL2Classical
