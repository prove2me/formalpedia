-- Prove2me | solution 1 for Formalism.L2.KerInert.FrLocB.mem_one_by_one_lattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:13:01.800125+00:00
-- url     : https://prove2.me/submissions/5c2043e4-0064-4dec-ada7-3a9d838c48f8

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_3a.hex_0c.Thm_Formalism_L2_KerInert_FrLocB_homL_le_intS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7}
theorem solution (x : Matrix (Fin 1) (Fin 1) D.host.E) :
    x ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) ↔ x 0 0 ∈ AAs D := by
  constructor
  · intro hx
    unfold YYl at hx
    induction hx using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨a, ha, A, hA, rfl⟩ := hB
      have hA' := homL_le_intS (D := D) 1 1 hA 0 0
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp hA'
      rw [Matrix.smul_apply, smul_eq_mul, ← hr, mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r ha
    | zero => exact Submodule.zero_mem _
    | add B C _ _ hB hC =>
      rw [Matrix.add_apply]
      exact Submodule.add_mem _ hB hC
    | smul r B _ hB =>
      rw [Matrix.smul_apply]
      exact Submodule.smul_mem _ r hB
  · intro hx
    have hx' : x = x 0 0 • (1 : Matrix (Fin 1) (Fin 1) D.host.E) := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [hx']
    unfold YYl
    refine Submodule.subset_span ?_
    rw [Set.mem_setOf_eq]
    refine ⟨x 0 0, hx, 1, ?_, rfl⟩
    unfold homL
    refine Submodule.subset_span ?_
    rw [Set.mem_setOf_eq]
    intro v hv
    rwa [Matrix.one_mulVec]
