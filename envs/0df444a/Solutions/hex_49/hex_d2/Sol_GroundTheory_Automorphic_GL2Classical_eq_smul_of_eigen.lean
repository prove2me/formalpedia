-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.eq_smul_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:01:15.246546+00:00
-- url     : https://prove2.me/submissions/6d75fced-f258-4cd5-8319-74a5f5859952

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Theorems.hex_86.hex_f9.Thm_GroundTheory_Automorphic_GL2Classical_qExpansion_coeff_sub_smul
import Theorems.hex_b1.hex_6d.Thm_GroundTheory_Automorphic_GL2Classical_eq_zero_of_eigen_of_coeff_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (p : ℕ) [NeZero p]
local notation "𝕢₁" => Function.Periodic.qParam 1
variable [Fact p.Prime]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f g : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (ev : ℕ → ℂ)
    (hf : ∀ (p : ℕ) [Fact p.Prime], heckeCusp N p k f = ev p • f)
    (hg : ∀ (p : ℕ) [Fact p.Prime], heckeCusp N p k g = ev p • g)
    (hf1 : (qExpansion 1 f).coeff 1 = 1) : g = (qExpansion 1 g).coeff 1 • f := by
  set c := (qExpansion 1 g).coeff 1
  have h := eq_zero_of_eigen_of_coeff_one (g - c • f) ev (fun p _ => by
    rw [map_sub, map_smul, hf p, hg p, smul_sub, smul_comm])
    (by rw [qExpansion_coeff_sub_smul, hf1, mul_one, sub_self])
  exact sub_eq_zero.1 h
end GroundTheory.Automorphic.GL2Classical
