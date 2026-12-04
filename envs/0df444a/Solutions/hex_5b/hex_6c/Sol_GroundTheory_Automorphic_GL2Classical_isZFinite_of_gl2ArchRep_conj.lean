-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isZFinite_of_gl2ArchRep_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:54:23.660481+00:00
-- url     : https://prove2.me/submissions/f7f58040-3d95-4200-9647-b99dd0a921de

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Theorems.hex_52.hex_0a.Thm_GroundTheory_Automorphic_GL2Classical_exists_uAction_center_eq_smul_of_gl2ArchRep_conj
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {φ : archSmooth ℚ 2} (g : (HarishChandra.gl 2)ˣ) (lam : Fin 2 → ℂ)
    (hup : ∀ a, HarishChandra.IsUpper a → gl2ArchRep (HarishChandra.conjU g (HarishChandra.e a)) φ = 0)
    (hH : ∀ k, gl2ArchRep (HarishChandra.conjU g (HarishChandra.e (k, k))) φ = lam k • φ) :
    IsZFinite φ := by
  unfold IsZFinite
  have hle : Submodule.span ℂ ((fun z => uAction z φ) '' ((isExpLieAlgebra ℚ 2).centerU : Set (UEnv ℚ 2))) ≤
      ℂ ∙ φ := by
    rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, hc⟩ := exists_uAction_center_eq_smul_of_gl2ArchRep_conj g lam hup hH hz
    show uAction z φ ∈ ℂ ∙ φ
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self φ)
  exact Submodule.finiteDimensional_of_le hle
end GroundTheory.Automorphic.GL2Classical
