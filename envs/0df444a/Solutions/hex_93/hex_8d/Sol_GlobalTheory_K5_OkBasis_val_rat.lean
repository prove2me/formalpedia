-- Prove2me | solution 1 for GlobalTheory.K5.OkBasis.val_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:02:58.489627+00:00
-- url     : https://prove2.me/submissions/867ea39a-28a5-4e7e-9b6e-ad0362da451a

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Theorems.hex_d2.hex_ef.Thm_GlobalTheory_K5_OkBasis_val_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
variable [Algebra ℚ_[p] L]
namespace GlobalTheory.K5.OkBasis
theorem _root_.solution (hφ : ∀ z, v (fromInt p L z) ≤ 1) {a : ℚ_[p]} (ha : a ≠ 0) :
    ∃ k : ℤ, v (algebraMap ℚ_[p] L a) = v (p : L) ^ k := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) a
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hx0 : x ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨m, hm⟩ := val_int v _ hφ hx0
  obtain ⟨n, hn⟩ := val_int v _ hφ hy0
  have hp0 : v (p : L) ≠ 0 := by
    haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact (Valuation.ne_zero_iff v).2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  refine ⟨(m : ℤ) - n, ?_⟩
  rw [map_div₀, map_div₀, zpow_sub₀ hp0, zpow_natCast, zpow_natCast, ← hm, ← hn]
  rfl
end GlobalTheory.K5.OkBasis
