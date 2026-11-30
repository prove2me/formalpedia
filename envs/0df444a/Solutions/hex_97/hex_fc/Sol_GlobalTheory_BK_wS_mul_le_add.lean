-- Prove2me | solution 1 for GlobalTheory.BK.wS_mul_le_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:39.843568+00:00
-- url     : https://prove2.me/submissions/b65df68d-65d5-409e-bac8-fb02a6730635

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
import Theorems.hex_27.hex_95.Thm_GlobalTheory_BK_wS_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e : ℕ} [Fact l.Prime]
omit [IsUnitBall O K] [Fact l.Prime]
namespace GlobalTheory.BK
theorem _root_.solution {s : ℕ} (hl : 2 ≤ l) (hs : s ≤ e) (q : ℕ) :
    wS K e (l * q) ≤ wS K e (q + s) := by
  by_cases h : q + s ≤ l * q
  · exact wS_anti e h
  · push_neg at h
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0
        have : s = 0 := by omega
        subst this
        nlinarith
      · exact h0
    have h1 : (q + s) / e < 2 := by
      rw [Nat.div_lt_iff_lt_mul he]
      nlinarith
    have h2 : ((q + s) / e).factorial = 1 := by
      interval_cases ((q + s) / e) <;> rfl
    have h3 : wS K e (q + s) = 1 := by
      rw [wS, h2, Nat.cast_one, norm_one]
    rw [h3]
    exact wS_le_one e _
end GlobalTheory.BK
