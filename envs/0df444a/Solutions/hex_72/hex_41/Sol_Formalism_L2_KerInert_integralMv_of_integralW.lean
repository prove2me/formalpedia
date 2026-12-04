-- Prove2me | solution 1 for Formalism.L2.KerInert.integralMv_of_integralW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:10:35.390886+00:00
-- url     : https://prove2.me/submissions/4706b972-deb0-48b7-8543-41b51665cd29

import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBe
import Definitions.hex_28.hex_36.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSv
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_89.hex_97.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp
import Theorems.hex_3f.hex_c2.Thm_Formalism_L2_G_Pend_mem_Wp_iff
import Theorems.hex_d4.hex_06.Thm_Formalism_L2_G_Pend_norm_wToC_le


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
theorem _root_.solution {σ : Type*} {F : MvPowerSeries σ ℂ_[p]} (h : IntegralW F) : Formalism.MainNotions.TaylorLogMetric.IntegralMv F := by
  intro n
  obtain ⟨w, hw⟩ := (mem_Wp_iff p _).1 (h n)
  show ‖_‖ ≤ 1
  rw [← hw]
  exact norm_wToC_le p w
end Formalism.L2.KerInert
