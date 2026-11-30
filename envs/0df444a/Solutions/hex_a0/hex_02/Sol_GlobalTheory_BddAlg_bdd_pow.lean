-- Prove2me | solution 1 for GlobalTheory.BddAlg.bdd_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:14:30.196468+00:00
-- url     : https://prove2.me/submissions/7c23d3d8-af72-4375-8313-40f7df02d677

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
import Theorems.hex_34.hex_35.Thm_GlobalTheory_BddAlg_bdd_mul
import Theorems.hex_2c.hex_84.Thm_GlobalTheory_BddAlg_bdd_of_intg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}
namespace GlobalTheory.BddAlg
theorem _root_.solution {S : MvPowerSeries σ K} (h : Bdd S) (n : ℕ) : Bdd (S ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact bdd_of_intg intg_one
  | succ n ih => rw [pow_succ]; exact bdd_mul ih h
end GlobalTheory.BddAlg
