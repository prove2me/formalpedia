-- Prove2me | solution 1 for GlobalTheory.T.p_divisible_differentials_torsion_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:24:13.643437+00:00
-- url     : https://prove2.me/submissions/5b8e3b7e-3a0a-4e40-95c0-4a9fbcd1c721

import Mathlib
import Definitions.hex_40.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleDifferentialsTorsionFree
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_bb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleDifferentialsTorsionFreeStatement
import Theorems.hex_9d.hex_d3.Thm_GlobalTheory_omega_eq_zero_of_smul_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.PrismaticDieudonneHodge → ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C], v.Integers O → ∀ [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : GlobalTheory.PDivGroup p O) (c : O) (w : G.omega), c ≠ 0 → c • w = 0 → w = 0 := by
  first | exact @GlobalTheory.omega_eq_zero_of_smul_eq_zero | exact GlobalTheory.omega_eq_zero_of_smul_eq_zero | (intros; apply GlobalTheory.omega_eq_zero_of_smul_eq_zero <;> assumption)
end _root_.GlobalTheory.T
