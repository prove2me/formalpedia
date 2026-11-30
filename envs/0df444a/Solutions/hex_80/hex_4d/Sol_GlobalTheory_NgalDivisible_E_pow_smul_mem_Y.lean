-- Prove2me | solution 1 for GlobalTheory.NgalDivisible.E_pow_smul_mem_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:30:35.343474+00:00
-- url     : https://prove2.me/submissions/0e8a7305-6966-4357-86b8-788b033183a9

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_af.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDivisibilityOfDescentDatum
import Theorems.hex_ce.hex_7c.Thm_GlobalTheory_NgalDivisible_E_pow_smul_mem_EM
import Theorems.hex_6b.hex_ee.Thm_GlobalTheory_BK_Descent_act_E_pow_smul
import Theorems.hex_c1.hex_81.Thm_GlobalTheory_BK_Descent_mem_invOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.NgalDivisible
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
variable (D : BKDat O K l e a ι η H)
namespace GlobalTheory.NgalDivisible
theorem _root_.solution (j : ℕ) {y : Vec K a ι} (hy : y ∈ D.Y) : E K l e ^ j • y ∈ D.Y := by
  rw [BKDat.Y, Descent.mem_invOf] at hy ⊢
  exact ⟨E_pow_smul_mem_EM D j hy.1, fun g => by rw [Descent.act_E_pow_smul, hy.2 g]⟩
end GlobalTheory.NgalDivisible
