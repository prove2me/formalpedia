-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.coe_sum_heckeFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:12:36.869485+00:00
-- url     : https://prove2.me/submissions/a9e807b3-3a06-4487-a0d6-5da5af0bf6cc

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Theorems.hex_40.hex_aa.Thm_GroundTheory_Automorphic_GL2Classical_eq_of_inv_mul_mem_Gamma0Level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (p : ℕ) [NeZero p] [Fact p.Prime] (ψ : cuspForms ℚ 2) :
    ((∑ g ∈ heckeFin N p, finRepCusp ℚ 2 g ψ : cuspForms ℚ 2) : AdelicGL ℚ 2 → ℂ) = heckeSum N p ψ := by
  classical
  rw [heckeFin, Finset.sum_image (fun a ha b hb hab => eq_of_inv_mul_mem_Gamma0Level N p ha hb
    (by rw [hab, inv_mul_cancel]; exact one_mem _))]
  funext x
  rw [Submodule.coe_sum, Finset.sum_apply]
  rfl
end GroundTheory.Automorphic.GL2Classical
