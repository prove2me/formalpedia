-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.Jop_weightPiece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:36:56.685055+00:00
-- url     : https://prove2.me/submissions/6e00cfc1-04e0-4762-800f-9c8dcf9b4c80

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_55.hex_73.Thm_GroundTheory_Automorphic_GL2Classical_Jop_Rop
import Theorems.hex_20.hex_c5.Thm_GroundTheory_Automorphic_GL2Classical_negJop_Lop
import Theorems.hex_a2.hex_94.Thm_GroundTheory_Automorphic_GL2Classical_Jop_T
import Theorems.hex_43.hex_7c.Thm_GroundTheory_Automorphic_GL2Classical_negJop_reflSpan
import Theorems.hex_0b.hex_d6.Thm_GroundTheory_Automorphic_GL2Classical_J_pow_apply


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
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {i : ℕ ⊕ ℕ} {v : cuspForms ℚ 2} (hv : v ∈ weightPiece f i) :
    Jop v = weightEig k i • v := by
  rcases i with j | j
  · obtain ⟨t, ht, rfl⟩ := hv
    exact J_pow_apply Jop_Rop (Jop_T f ht) j
  · obtain ⟨s, hs, rfl⟩ := hv
    have := J_pow_apply negJop_Lop (negJop_reflSpan f hs) j
    rw [LinearMap.neg_apply, neg_eq_iff_eq_neg, ← _root_.neg_smul] at this
    exact this
end GroundTheory.Automorphic.GL2Classical
