-- Prove2me | solution 1 for Formalism.L2.KerInert.teich_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:26:49.619482+00:00
-- url     : https://prove2.me/submissions/6b8bb848-d4ea-4d9f-b8f1-9630b8b5e062

import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBe
import Definitions.hex_28.hex_36.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSv
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_89.hex_97.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp
import Theorems.hex_44.hex_89.Thm_Formalism_L2_KerInert_sig_teich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open MvPowerSeries Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend Formalism.MainNotions.J
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.KerInert
theorem _root_.solution {y : kb p} (hy : y ^ (p ^ 2) = y) :
    pairHom p (WittVector.teichmuller p y) ∈ Subring.closure (gensP p) := by
  by_cases h0 : y = 0
  · rw [h0, WittVector.teichmuller_zero, map_zero]
    exact zero_mem _
  · apply Subring.subset_closure
    refine ⟨wToC p (WittVector.teichmuller p y), ?_, ?_⟩
    · have h1 : y ^ (p ^ 2 - 1) * y = 1 * y := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos), hy, one_mul]
      have h2 : y ^ (p ^ 2 - 1) = 1 := mul_right_cancel₀ h0 h1
      rw [← map_pow, ← map_pow, h2, map_one, map_one]
    · show (wToC p (WittVector.teichmuller p y), wToC p (Formalism.MainNotions.FormalGroupSystem.sigW p (WittVector.teichmuller p y))) = _
      rw [sig_teich, map_pow, map_pow]
end Formalism.L2.KerInert
