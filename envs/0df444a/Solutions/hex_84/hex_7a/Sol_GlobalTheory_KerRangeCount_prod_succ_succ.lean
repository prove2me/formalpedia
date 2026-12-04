-- Prove2me | solution 1 for GlobalTheory.KerRangeCount.prod_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:22:47.162194+00:00
-- url     : https://prove2.me/submissions/2edad9cd-6366-4626-a9c0-5c50ffc19a4f

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory GlobalTheory.KerRangeCount
namespace GlobalTheory.KerRangeCount
theorem _root_.solution (q : ℤ) (n a : ℕ) : ∏ i ∈ Finset.range (a + 1), (q ^ (n + 1) - q ^ i) =
    (q ^ (n + 1) - 1) * q ^ a * ∏ i ∈ Finset.range a, (q ^ n - q ^ i) := by
  rw [Finset.prod_range_succ', Finset.prod_congr rfl
    (fun i _ => (by ring : q ^ (n + 1) - q ^ (i + 1) = q * (q ^ n - q ^ i))), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range]
  ring
end GlobalTheory.KerRangeCount
