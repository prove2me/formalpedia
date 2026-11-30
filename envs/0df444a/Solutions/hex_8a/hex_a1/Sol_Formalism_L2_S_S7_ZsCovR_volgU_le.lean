-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovR.volgU_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:43:37.900443+00:00
-- url     : https://prove2.me/submissions/0b1f9df2-40d7-449a-89b6-dbf84e792534

import Definitions.hex_8a.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaCovolume
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_90.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassRatioBoundPower
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
import Definitions.hex_4f.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLevelGen
import Definitions.hex_f1.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeVolRatio
import Definitions.hex_38.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovR
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovR
open NumberField Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.IwasawaCovolume
namespace Formalism.L2.S.S7.ZsCovR
theorem _root_.solution (N : ℕ) : volgU N ≤ 7 ^ (N * N) := by
  unfold volgU
  calc ∏ i ∈ Finset.range N, (2 * Real.pi) ^ (i + 1) / ((i.factorial : ℕ) : ℝ)
      ≤ ∏ _i ∈ Finset.range N, (7 : ℝ) ^ N := by
        refine Finset.prod_le_prod (fun i _ => by positivity) fun i hi => ?_
        have hi' : i + 1 ≤ N := Finset.mem_range.1 hi
        have hf : (1 : ℝ) ≤ ((i.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero i)
        have h2pi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
        calc (2 * Real.pi) ^ (i + 1) / ((i.factorial : ℕ) : ℝ) ≤ (2 * Real.pi) ^ (i + 1) :=
              div_le_self (by positivity) hf
          _ ≤ 7 ^ (i + 1) := pow_le_pow_left₀ (by positivity) h2pi _
          _ ≤ 7 ^ N := pow_le_pow_right₀ (by norm_num) hi'
    _ = (7 : ℝ) ^ (N * N) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]
end Formalism.L2.S.S7.ZsCovR
