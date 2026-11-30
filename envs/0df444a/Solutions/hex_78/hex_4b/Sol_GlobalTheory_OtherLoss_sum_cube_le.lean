-- Prove2me | solution 1 for GlobalTheory.OtherLoss.sum_cube_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:12:21.224781+00:00
-- url     : https://prove2.me/submissions/2b42af16-d40a-47ad-a4ce-3edab15ae0e4

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_b4.hex_9a.Def_Development_AutomorphicArithmetic_OrbitLabellings_TwoPowDvdSubOrAddOneOfOddAddOrderOfHP
import Definitions.hex_9a.hex_d0.Def_Development_AutomorphicArithmetic_OrbitLabellings_SumLogDivCubeLeOfTwoPowDvd
import Definitions.hex_75.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OtherLossSum
import Theorems.hex_d5.hex_31.Thm_Formalism_HC_Frame_ord_le_o_mul_two_pow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_cc.hex_c5.Thm_UpperTheory_sum_log_div_cube_le_of_two_pow_dvd
import Theorems.hex_dd.hex_b4.Thm_UpperTheory_two_pow_dvd_sub_or_add_one_of_odd_addOrderOf_hP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
namespace GlobalTheory.OtherLoss
open Formalism.MainNotions.G
private theorem cube_real (x k n : ℝ) (hx : 1 ≤ x) (hk : k ≤ x ^ 5) (hn : x ^ 2 ≤ n) :
    k * (Real.log n / n ^ 3) ≤ 2 := by
  have hx0 : 0 < x := by linarith
  have hn1 : 1 ≤ n := (one_le_pow₀ hx).trans hn
  set s := Real.sqrt n with hs
  have hss : n = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hxs : x ≤ s := Real.le_sqrt_of_sq_le hn
  have hs0 : 0 < s := by linarith
  have hl : Real.log n ≤ 2 * s := by
    rw [hss, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hs0
    push_cast
    linarith
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hk' : k ≤ s ^ 5 := hk.trans (pow_le_pow_left₀ hx0.le hxs 5)
  calc k * (Real.log n / n ^ 3) ≤ s ^ 5 * (2 * s / n ^ 3) := by gcongr
    _ = 2 := by rw [hss]; field_simp
private theorem cube_sizes {D : D7} {L : SizeData₂ D} (hSz : SizesAt L) :
    (D.R.k : ℝ) * (Real.log ((2 : ℝ) ^ D.R.e) / ((2 : ℝ) ^ D.R.e) ^ 3) ≤ 2 := by
  obtain ⟨hN, -, hK, -⟩ := hSz
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have he := L.sc.eps_pos
  have he' := L.sc.eps_lt
  have hk : (D.R.k : ℝ) ≤ L.sc.x ^ 5 := by
    refine hK.2.trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hx1.le ?_
    unfold Formalism.MainNotions.szTh
    push_cast
    linarith
  have h1 : (D.R.n : ℝ) ≤ (D.R.o : ℝ) * (2 : ℝ) ^ D.R.e := by
    exact_mod_cast D.R.toFrame.ord_le_o_mul_two_pow
  have h2 : L.sc.x ^ (L.sc.eps / 100) * L.sc.x ^ 2 ≤ (D.R.n : ℝ) := by
    refine le_trans ?_ hN.1
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    refine Real.rpow_le_rpow_of_exponent_le hx1.le ?_
    unfold Formalism.MainNotions.szTh
    push_cast
    linarith
  have h3 : (D.R.o : ℝ) * (2 : ℝ) ^ D.R.e ≤ L.sc.x ^ (L.sc.eps / 100) * (2 : ℝ) ^ D.R.e :=
    mul_le_mul_of_nonneg_right L.o_tie (by positivity)
  have hn : L.sc.x ^ 2 ≤ (2 : ℝ) ^ D.R.e :=
    le_of_mul_le_mul_left (h2.trans (h1.trans h3)) (Real.rpow_pos_of_pos hx0 _)
  exact cube_real _ _ _ hx1.le hk hn
end GlobalTheory.OtherLoss
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.OtherLoss
open Formalism.MainNotions.G
namespace GlobalTheory.OtherLoss
theorem _root_.solution {D : D7} {L : SizeData₂ D} (h : SizesAt L) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (D.R.k : ℝ) * ∑ p ∈ S, (if IsCs D p then Real.log p / (p : ℝ) ^ 3 else 0) ≤ 2 := by
  rw [← Finset.sum_filter]
  have he : 1 ≤ D.R.e := le_trans one_le_two D.host.two_le_e
  have hM := UpperTheory.sum_log_div_cube_le_of_two_pow_dvd D.R.e he (S.filter fun p => IsCs D p) (fun p hp => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
    exact (UpperTheory.two_pow_dvd_sub_or_add_one_of_odd_addOrderOf_hP D p (hS p a) b.1 b.2.1).1)
  exact (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)).trans (cube_sizes h)
end GlobalTheory.OtherLoss
