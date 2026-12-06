-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.gkfSpan_liftCusp_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:31:28.559107+00:00
-- url     : https://prove2.me/submissions/4824a071-e91d-4d78-b31a-e59cc1ea133f

import Mathlib
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Definitions.hex_71.hex_c2.Def_GroundTheory_AutomorphicForms_GL2Classical_Irreducible
import Theorems.hex_cf.hex_4a.Thm_GroundTheory_Automorphic_GL2Classical_exists_ne_zero_mem_translateSpanCusp
import Theorems.hex_a9.hex_4c.Thm_GroundTheory_Automorphic_GL2Classical_finRepCusp_mem_translateSpanCusp
import Theorems.hex_5a.hex_1e.Thm_GroundTheory_Automorphic_GL2Classical_gkfSpan_le
import Theorems.hex_e1.hex_f4.Thm_GroundTheory_Automorphic_GL2Classical_gkfSpan_le_weightSpan
import Theorems.hex_65.hex_9c.Thm_GroundTheory_Automorphic_GL2Classical_liftCusp_mem_of_le_translateSpanCusp
import Theorems.hex_b9.hex_ec.Thm_GroundTheory_Automorphic_GL2Classical_liftCusp_ne_zero
import Theorems.hex_34.hex_d2.Thm_GroundTheory_Automorphic_GL2Classical_mem_gkfSpan_self
import Theorems.hex_e1.hex_0c.Thm_GroundTheory_Automorphic_GL2Classical_weight_pos_of_coeff_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
local notation "𝕢₁" => Function.Periodic.qParam 1
variable {N : ℕ} [NeZero N] {k : ℤ}
theorem solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hf : ∀ (p : ℕ) [Fact p.Prime], ∃ c : ℂ, heckeCusp N p k f = c • f)
    (hf1 : (qExpansion 1 f).coeff 1 = 1) :
    gkfSpan (liftCusp f) ≠ ⊥ ∧ ∀ W : Submodule ℂ (cuspForms ℚ 2), IsGKFStable W →
      W ≤ gkfSpan (liftCusp f) → W = ⊥ ∨ W = gkfSpan (liftCusp f) := by
  classical
  let ev : ℕ → ℂ := fun p => if h : p.Prime then (haveI : Fact p.Prime := ⟨h⟩; Classical.choose (hf p)) else 0
  have hev : ∀ (p : ℕ) [Fact p.Prime], heckeCusp N p k f = ev p • f := by
    intro p hp
    have h := Classical.choose_spec (@hf p ⟨hp.out⟩)
    simp only [ev, dif_pos hp.out]
    exact h
  have hk := weight_pos_of_coeff_one f hf1
  refine ⟨fun h => liftCusp_ne_zero f hf1 ?_, fun W hW hWle => ?_⟩
  · have := mem_gkfSpan_self (liftCusp f)
    rw [h] at this
    exact (Submodule.mem_bot ℂ).1 this
  · by_cases hW0 : W = ⊥
    · exact Or.inl hW0
    · right
      obtain ⟨t, htT, ht0, htW⟩ :=
        exists_ne_zero_mem_translateSpanCusp f hk hW (hWle.trans (gkfSpan_le_weightSpan f)) hW0
      have hY : liftCusp f ∈ W ⊓ translateSpanCusp f :=
        liftCusp_mem_of_le_translateSpanCusp f ev hev hf1 (W ⊓ translateSpanCusp f) inf_le_right
          (fun g y hy => ⟨hW.2.2 g y hy.1, finRepCusp_mem_translateSpanCusp f g hy.2⟩)
          (fun h => ht0 ((Submodule.mem_bot ℂ).1 (h ▸ ⟨htW, htT⟩)))
      exact le_antisymm hWle (gkfSpan_le hW hY.1)
