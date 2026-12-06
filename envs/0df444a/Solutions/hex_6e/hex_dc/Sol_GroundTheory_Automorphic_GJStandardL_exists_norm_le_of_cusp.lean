-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.exists_norm_le_of_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:45:54.965392+00:00
-- url     : https://prove2.me/submissions/6fa42fea-9b18-4fc6-ad46-5e99bd2f6c3d

import Mathlib
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Definitions.hex_95.hex_c9.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLPartial
import Theorems.hex_96.hex_fd.Thm_GroundTheory_Automorphic_Adele2_splitEquiv_apply
import Theorems.hex_a3.hex_e7.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_le_of_mem_cuspForms
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (hn : 0 < n) {φ : AdelicGLn.AdelicGL K n → ℂ}
    (hφ : φ ∈ AutomorphicForm.cuspForms K n)
    (hA : ∀ (t : {r : ℝ // 0 < r}) (x : AdelicGLn.AdelicGL K n), φ (Reduction.centralSection K n t * x) = φ x) :
    ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C := by
  obtain ⟨C, hC⟩ := CuspidalSpectrum.exists_norm_le_of_mem_cuspForms hφ
  refine ⟨C, fun y ↦ ?_⟩
  set p := (GJGlobal.splitEquiv (K := K) hn).symm y
  have hy : y = (p.1 : AdelicGLn.AdelicGL K n) * Reduction.centralSection K n p.2 := by
    rw [← GJGlobal.splitEquiv_apply hn p, MeasurableEquiv.apply_symm_apply]
  rw [hy, ← Reduction.centralSection_mul_comm, hA]
  exact hC _ p.1.2
end GroundTheory.Automorphic.GJStandardL
