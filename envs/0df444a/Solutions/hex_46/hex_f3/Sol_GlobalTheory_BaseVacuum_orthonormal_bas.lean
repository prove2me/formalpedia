-- Prove2me | solution 1 for GlobalTheory.BaseVacuum.orthonormal_bas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:45:12.154536+00:00
-- url     : https://prove2.me/submissions/e57ada61-691c-4665-8c22-295901e82d9d

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_e6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalBasisBlockVacuumLatticeBasisFamily
import Theorems.hex_84.hex_9b.Thm_GlobalTheory_BaseVacuum_hYY_putB
import Theorems.hex_de.hex_7b.Thm_GlobalTheory_BaseVacuum_trace_xv
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
noncomputable section
open GlobalTheory GlobalTheory.BaseVacuum
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace GlobalTheory.BaseVacuum
theorem _root_.solution (B : Base D cc δ) (n n' : ℕ) : TaylorLogMetric.Orthonormal D (bas B n n') := by
  intro i j
  unfold bas
  rw [hYY_putB]
  by_cases hk : (ixE D n n' i).1 = (ixE D n n' j).1
  · rw [if_pos hk, map_sum]
    have := trace_xv B (ixE D n n' i).2 (ixE D n n' j).2
    rw [map_sum] at this
    rw [this]
    congr 1
    apply propext
    constructor
    · intro h
      exact (ixE D n n').injective (Prod.ext hk h)
    · intro h
      rw [h]
  · rw [if_neg hk, if_neg]
    intro h
    exact hk (by rw [h])
end GlobalTheory.BaseVacuum
