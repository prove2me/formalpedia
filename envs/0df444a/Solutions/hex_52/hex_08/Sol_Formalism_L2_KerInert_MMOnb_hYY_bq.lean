-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.hYY_bq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:03:26.569739+00:00
-- url     : https://prove2.me/submissions/9d0d4aef-9a82-45a2-9938-f51d4a158e33

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_ba.hex_22.Thm_Formalism_L2_KerInert_MMOnb_hYY_one
import Theorems.hex_0c.hex_b1.Thm_Formalism_L2_KerInert_MMOnb_sum_pos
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
theorem solution {m : ℕ} (e : Fin m → Matrix (Fin 1) (Fin 1) D.host.E) (n : Fin m → ℕ)
    (Q : Fin m → Matrix (Fin 4) (Fin 4) ℤ) (ik jl : Fin m × Fin 4) :
    hYY D (bq e n Q ik) (bq e n Q jl) =
      (((∑ j, (Q ik.1 ik.2 j : ℚ) * (Q jl.1 jl.2 j : ℚ)) / ((n ik.1 : ℚ) * (n jl.1 : ℚ)) : ℚ) : D.host.K) *
        hYY D (e ik.1) (e jl.1) := by
  rw [hYY_one]
  unfold hYY
  have inner : ∑ a, ∑ c, bq e n Q ik a c * D.host.conj (bq e n Q jl a c) =
      algebraMap D.host.K D.host.E
        (((∑ j, (Q ik.1 ik.2 j : ℚ) * (Q jl.1 jl.2 j : ℚ)) / ((n ik.1 : ℚ) * (n jl.1 : ℚ)) : ℚ) : D.host.K) *
        (e ik.1 0 0 * D.host.conj (e jl.1 0 0)) := by
    rw [map_ratCast]
    simp only [bq, Matrix.of_apply, map_mul, map_div₀, map_intCast, map_natCast]
    rw [sum_pos (fun j => (Q ik.1 ik.2 j : D.host.E) / (n ik.1 : D.host.E) * e ik.1 0 0 *
      ((Q jl.1 jl.2 j : D.host.E) / (n jl.1 : D.host.E) * D.host.conj (e jl.1 0 0)))]
    push_cast
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [inner, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
