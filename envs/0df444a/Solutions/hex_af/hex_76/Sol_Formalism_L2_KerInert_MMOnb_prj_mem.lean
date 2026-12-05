-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.prj_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:20:31.637449+00:00
-- url     : https://prove2.me/submissions/14f089d9-bf48-41f9-978d-a17c2cd7e9fd

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_bd.hex_17.Thm_Formalism_L2_KerInert_MMOnb_homL_le_intS
import Theorems.hex_cc.hex_34.Thm_Formalism_L2_KerInert_MMOnb_isInt_mul
import Theorems.hex_d3.hex_1b.Thm_Formalism_L2_KerInert_MMOnb_mem_stdL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
theorem solution (a c : Fin 2) {y : Matrix (Fin 2) (Fin 2) D.host.E}
    (hy : y ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) (Formalism.MainNotions.StandardLatticesGL3.stdL D 2)) :
    prj a c y ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) := by
  have key : YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) ≤
      (YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1)).comap (prj (D := D) a c) := by
    conv_lhs => unfold YYl
    rw [Submodule.span_le]
    rintro B ⟨a', ha', A, hA, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    have hAi := homL_le_intS (D := D) 2 2 hA
    have hmem : prj a c A ∈ homL D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) := by
      apply Submodule.subset_span
      intro x hx
      rw [mem_stdL] at hx ⊢
      intro i
      change (∑ j, (prj (D := D) a c A) i j * x j) ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)
      simp only [prj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Fin.sum_univ_one]
      exact isInt_mul (hAi a c) (hx 0)
    have e : prj (D := D) a c (a' • A) = a' • prj (D := D) a c A := by
      ext; simp [prj]
    rw [e]
    unfold YYl
    exact Submodule.subset_span ⟨a', ha', _, hmem, rfl⟩
  exact key hy
