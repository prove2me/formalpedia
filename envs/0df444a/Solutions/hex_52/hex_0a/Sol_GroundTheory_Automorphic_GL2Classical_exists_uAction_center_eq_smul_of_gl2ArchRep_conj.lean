-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_uAction_center_eq_smul_of_gl2ArchRep_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:51:31.847841+00:00
-- url     : https://prove2.me/submissions/3ab0c0da-b21e-4ee6-be10-474f99a271ee

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Theorems.hex_c5.hex_d7.Thm_GroundTheory_Automorphic_GL2Classical_gl2ArchRep_gl2Complexify
import Theorems.hex_7f.hex_7f.Thm_GroundTheory_Automorphic_GL2Classical_gl2Complexify_mem_center
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_92.hex_54.Thm_GroundTheory_Automorphic_HarishChandra_rep_center_apply_mem_span_of_conj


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
theorem _root_.solution {φ : archSmooth ℚ 2}
    (g : (HarishChandra.gl 2)ˣ) (lam : Fin 2 → ℂ)
    (hup : ∀ a, HarishChandra.IsUpper a → gl2ArchRep (HarishChandra.conjU g (HarishChandra.e a)) φ = 0)
    (hH : ∀ k, gl2ArchRep (HarishChandra.conjU g (HarishChandra.e (k, k))) φ = lam k • φ)
    {z : UEnv ℚ 2} (hz : z ∈ (isExpLieAlgebra ℚ 2).centerU) :
    ∃ c : ℂ, uAction z φ = c • φ := by
  rw [← gl2ArchRep_gl2Complexify]
  exact HarishChandra.rep_center_apply_mem_span_of_conj gl2ArchRep g lam hup hH (gl2Complexify_mem_center hz)
end GroundTheory.Automorphic.GL2Classical
