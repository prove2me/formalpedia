-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.mem_one_by_one_lattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:23:59.142105+00:00
-- url     : https://prove2.me/submissions/6f0eddd3-1186-4d15-8ddf-1c5983eeb2ac

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_bd.hex_17.Thm_Formalism_L2_KerInert_MMOnb_homL_le_intS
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
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
theorem solution (x : Matrix (Fin 1) (Fin 1) D.host.E) :
    x ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) ↔ x 0 0 ∈ AAs D := by
  constructor
  · intro hx
    let ev : Matrix (Fin 1) (Fin 1) D.host.E →ₗ[𝓞 D.host.E] D.host.E :=
      { toFun := fun M => M 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have key : YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) ≤ (AAs D).comap ev := by
      unfold YYl
      rw [Submodule.span_le]
      rintro B ⟨a, ha, A, hA, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      have hAi := homL_le_intS (D := D) 1 1 hA 0 0
      obtain ⟨r, hr⟩ := Submodule.mem_one.1 hAi
      show (a • A) 0 0 ∈ AAs D
      rw [Matrix.smul_apply, smul_eq_mul, ← hr, mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r ha
    exact key hx
  · intro hx
    have h1 : (1 : Matrix (Fin 1) (Fin 1) D.host.E) ∈ homL D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) :=
      Submodule.subset_span (fun v hv => by simpa using hv)
    have e : x = x 0 0 • (1 : Matrix (Fin 1) (Fin 1) D.host.E) := by
      refine Matrix.ext fun i j => ?_
      fin_cases i; fin_cases j; simp
    rw [e]
    unfold YYl
    exact Submodule.subset_span ⟨x 0 0, hx, 1, h1, rfl⟩
