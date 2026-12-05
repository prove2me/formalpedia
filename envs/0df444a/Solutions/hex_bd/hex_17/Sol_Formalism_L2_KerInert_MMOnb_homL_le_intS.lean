-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.homL_le_intS
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:20:23.383337+00:00
-- url     : https://prove2.me/submissions/e7efdbde-5869-4cad-aba3-573aa72893c4

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_8f.hex_19.Thm_Formalism_L2_KerInert_MMOnb_isInt_one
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
theorem solution (N N' : ℕ) : homL D (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N') ≤ intS (D := D) N N' := by
  unfold homL
  rw [Submodule.span_le]
  intro A hA a c
  have h1 : Pi.single c (1 : D.host.E) ∈ Formalism.MainNotions.StandardLatticesGL3.stdL D N := by
    rw [mem_stdL]
    intro i
    by_cases h : i = c
    · subst h; simpa using (isInt_one (D := D))
    · simp [Pi.single_apply, h]
  have h2 := (mem_stdL _).1 (hA _ h1) a
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
