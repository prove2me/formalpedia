-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.Conj.maps_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:08:09.778194+00:00
-- url     : https://prove2.me/submissions/ffb86b97-3fbb-472d-9b7e-0b23b55956ab

import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_9a.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
import Theorems.hex_2d.hex_17.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_spanLt_mono
import Theorems.hex_74.hex_76.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_sub_mem_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Conj
variable {n r : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.Pf.IdBlocks2.Conj
theorem _root_.solution (e : Fin r → Fin n → ℂ) (m : Matrix (Fin n) (Fin n) ℂ)
    (hm : ∀ b : Fin r, m *ᵥ e b - e b ∈ spanLt e b.1) (a : ℕ) :
    ∀ w ∈ spanLt e a, m *ᵥ w ∈ spanLt e a := by
  intro w hw
  have h := sub_mem_of e m hm a w (spanLt_mono e (Nat.le_succ a) hw)
  have := Submodule.add_mem _ h hw
  rwa [sub_add_cancel] at this
end Formalism.L2.SG.Pf.IdBlocks2.Conj
