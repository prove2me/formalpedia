-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.dual_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:20.224863+00:00
-- url     : https://prove2.me/submissions/f6bb6ccc-fce8-4a3b-a245-eb53abdff5df

import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
import Theorems.hex_ce.hex_11.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_relIndex_mulDual
import Theorems.hex_ac.hex_cb.Thm_Formalism_BasicNotions_factXm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_61.hex_6a.Thm_Formalism_MainNotions_flipTwoThree_b_finrank_host
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) : DualIdx D := by
  intro u M _
  refine ⟨fun i hi L hL hT => ?_, fun L hL hT => ?_⟩
  · rw [relIndex_mulDual (D.sp.X i) L _ hT (pow_ne_zero _ (D.mem u).A.T_prime.ne_zero) M,
      Formalism.MainNotions.flipTwoThree.b_finrank_host, D.sp.X_rank i hi]
  · have hN : D.R.N D.R.m - 1 = D.R.rankX' := by
      have := Formalism.BasicNotions.factXm D.R
      omega
    rw [relIndex_mulDual D.sp.X' L 1 hT one_ne_zero M, Formalism.MainNotions.flipTwoThree.b_finrank_host, D.sp.X'_rank, hN]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
