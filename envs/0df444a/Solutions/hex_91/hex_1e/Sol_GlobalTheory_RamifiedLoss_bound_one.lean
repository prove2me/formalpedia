-- Prove2me | solution 1 for GlobalTheory.RamifiedLoss.bound_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:35:27.212822+00:00
-- url     : https://prove2.me/submissions/2b8e4ca4-3792-42e0-bc7c-d885732c7f80

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_ae.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedTau1NeRamifiedTau2
import Theorems.hex_ac.hex_ee.Thm_GlobalTheory_RamifiedLoss_f_eq
import Theorems.hex_74.hex_2f.Thm_GlobalTheory_RamifiedLoss_abs_E_le
import Theorems.hex_98.hex_38.Thm_Formalism_BasicNotions_factEtaMean
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8e.hex_bb.Thm_GlobalTheory_FockDegreeGap_ranks_le
import Theorems.hex_f0.hex_0a.Thm_GlobalTheory_HCEntries_one_le_b
import Theorems.hex_e1.hex_9d.Thm_GlobalTheory_HCEntries_one_le_k
import Theorems.hex_ab.hex_3d.Thm_GlobalTheory_HCEntries_one_le_letterBlockLength
import Theorems.hex_75.hex_71.Thm_GlobalTheory_HCEntries_one_le_n
import Theorems.hex_07.hex_2c.Thm_GlobalTheory_HCEntries_one_le_scL
import Theorems.hex_7f.hex_ca.Thm_GlobalTheory_TypeLoss_exists_over
import Theorems.hex_35.hex_dc.Thm_GlobalTheory_TypeLoss_padic_log_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.RamifiedLoss
open Formalism.MainNotions.G GlobalTheory.HCEntries GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.RamifiedLoss
theorem _root_.solution {X : ErrX D} {K : Formalism.MainNotions.G.Consts} {c : ErrC} (hE : L.EDef X K c) (h : SizesAt L) (P : ParameterChoice' D L)
    (hx : 2 ≤ L.sc.x) (C : ℝ) (hC : FactDGam D C) (u : D.what₂.Word) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) :
    ∑ w ∈ L.supp.filter (fun w => D.what₂.places.resChar w = D.host.d ∧ D.what₂.places.resChar w ≠ (D.mem u).A.T ∧
      D.what₂.places.resChar w ∉ L.gTypes), |SizeData₂.sz w (L.E u j w)| ≤ (2 * |C| + 4) * L.B0 := by
  have hp : D.host.d.Prime := D.host.hyp.2.1
  obtain ⟨S, hS⟩ := GlobalTheory.TypeLoss.exists_over D _ hp
  have hb := one_le_b L
  have hL := one_le_scL L
  have hk := one_le_k D
  have hf : (1 : ℝ) ≤ D.R.f := by linarith [f_eq D, one_le_n D]
  have hm : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (by have := D.R.two_le_m; omega : 1 ≤ D.R.m)
  set A : ℝ := (padicValNat D.host.d (D.mem u).C.DGam : ℝ) + 2 * (D.R.f : ℝ) * L.sc.b with hA
  have hA0 : 0 ≤ A := by positivity
  have hl : ∀ w : D.what₂.places.Pl, 0 ≤ lw D.what₂.LL (D.plEq w) * (D.what₂.places.ramIdx w : ℝ) := fun w =>
    mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have s1 : ∑ w ∈ L.supp.filter (fun w => D.what₂.places.resChar w = D.host.d ∧
      D.what₂.places.resChar w ≠ (D.mem u).A.T ∧ D.what₂.places.resChar w ∉ L.gTypes), |SizeData₂.sz w (L.E u j w)| ≤
      2 * A * Real.log D.host.d := by
    rw [← factEtaMean D _ hp S hS, Finset.mul_sum]
    refine (Finset.sum_le_sum fun w hw => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun w hw => (hS w).2 (Finset.mem_filter.1 hw).2.1) fun w _ _ => mul_nonneg (by linarith) (hl w))
    obtain ⟨-, a1, a2, a3⟩ := Finset.mem_filter.1 hw
    have e : SizeData₂.sz w (L.E u j w) =
        2 * (lw D.what₂.LL (D.plEq w) * (D.what₂.places.ramIdx w : ℝ)) * L.E u j w := by
      unfold SizeData₂.sz SizeData₂.lwP
      ring
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hl w))]
    have := mul_le_mul_of_nonneg_left (abs_E_le hE h P hx u j hj w a1 a2 a3) (mul_nonneg zero_le_two (hl w))
    linarith
  have hlog : Real.log D.host.d ≤ L.sc.L := by
    obtain ⟨-, -, -, -, -, -, hQ, -⟩ := h
    refine hQ.2.2.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le L.sc.one_lt_alt.le ?_)
    unfold szTh
    linarith [L.sc.eps_pos]
  have hB : L.B0 = D.R.f * D.R.m * L.sc.b * L.sc.L := rfl
  have hB1 : D.R.f * L.sc.b * L.sc.L ≤ L.B0 := by
    rw [hB, show (D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L = D.R.m * (D.R.f * L.sc.b * L.sc.L) by ring]
    exact le_mul_of_one_le_left (by positivity) hm
  have hB2 : D.R.f * L.sc.b ≤ L.B0 := (le_mul_of_one_le_right (by positivity) hL).trans hB1
  have t1 : D.R.f * L.sc.b * Real.log D.host.d ≤ L.B0 :=
    (mul_le_mul_of_nonneg_left hlog (by positivity)).trans hB1
  have t2 : (padicValNat D.host.d (D.mem u).C.DGam : ℝ) * Real.log D.host.d ≤ |C| * L.B0 := by
    have hN : (1 : ℝ) ≤ D.R.N D.R.m := by linarith [(ranks_le D).1]
    have hη0 := L.etaSz_pos.le
    have ht := one_le_letterBlockLength D
    have hNη : (D.R.N D.R.m : ℝ) ^ 2 ≤ L.etaSz := by
      have a1 := P.h0_ge.2.2.2.2.1
      have a2 : LevelStarExponents.h0 L ≤ L.etaSz := div_le_self hη0 hm
      have a3 : (D.R.N D.R.m : ℝ) ^ 2 ≤ (D.R.N D.R.m : ℝ) ^ 3 := pow_le_pow_right₀ hN (by norm_num)
      have a4 : 0 ≤ (D.R.N D.R.m : ℝ) ^ 3 := by positivity
      linarith
    have hfη : (D.R.f : ℝ) * L.etaSz ≤ L.sc.b := by
      have a1 := P.eta_le
      rw [le_div_iff₀ (by positivity)] at a1
      have a2 : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 3 * (D.R.k : ℝ) ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (one_le_pow₀ hk)
      calc _ ≤ (D.R.f : ℝ) * L.etaSz * ((D.R.t : ℝ) ^ 3 * (D.R.k : ℝ) ^ 3) :=
            le_mul_of_one_le_right (by positivity) a2
        _ = L.etaSz * ((D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3) := by ring
        _ ≤ _ := a1
    have hfN : (1 : ℝ) ≤ D.R.f * D.R.N D.R.m := one_le_mul_of_one_le_of_one_le hf hN
    have l0 : 0 ≤ Real.log ((D.R.f : ℝ) * D.R.N D.R.m) := Real.log_nonneg hfN
    have l1 : Real.log ((D.R.f : ℝ) * D.R.N D.R.m) ≤ D.R.f * D.R.N D.R.m :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have l2 : (D.R.f : ℝ) * D.R.N D.R.m * Real.log ((D.R.f : ℝ) * D.R.N D.R.m) ≤ L.B0 :=
      calc _ ≤ (D.R.f : ℝ) * D.R.N D.R.m * (D.R.f * D.R.N D.R.m) := mul_le_mul_of_nonneg_left l1 (by linarith)
        _ = D.R.f * (D.R.f * (D.R.N D.R.m : ℝ) ^ 2) := by ring
        _ ≤ D.R.f * L.sc.b :=
            mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hNη (by linarith)).trans hfη) (by linarith)
        _ ≤ L.B0 := hB2
    calc _ ≤ Real.log ((D.mem u).C.DGam : ℝ) := GlobalTheory.TypeLoss.padic_log_le _ _ hp
      _ ≤ C * ((D.R.f : ℝ) * D.R.N D.R.m * Real.log ((D.R.f : ℝ) * D.R.N D.R.m)) := by
          rw [← mul_assoc, ← mul_assoc]; exact hC u
      _ ≤ |C| * ((D.R.f : ℝ) * D.R.N D.R.m * Real.log ((D.R.f : ℝ) * D.R.N D.R.m)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (by linarith) l0)
      _ ≤ _ := mul_le_mul_of_nonneg_left l2 (abs_nonneg _)
  refine s1.trans ?_
  rw [hA]
  linarith
end GlobalTheory.RamifiedLoss
