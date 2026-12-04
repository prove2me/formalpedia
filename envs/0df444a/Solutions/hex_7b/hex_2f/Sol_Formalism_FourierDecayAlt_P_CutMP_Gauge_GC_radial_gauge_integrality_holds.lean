-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.radial_gauge_integrality_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:19:57.160233+00:00
-- url     : https://prove2.me/submissions/9925e276-3543-42ae-87d5-3d32bdad4363

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_2f.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NotCdomRaiseOfLt
import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommonEigenvectors
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_f7.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRInt
import Theorems.hex_71.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_GTRIntPf_sum_int
import Theorems.hex_bb.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_GTRIntPf_first_weight_half_integral
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GTRIntPf
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTRInt := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' hpl hk ρ
  obtain ⟨hOK, hz, hz', hTz, hTz', hty, hty'⟩ := hpl
  have hT : 0 < Tz P.k P.r z := by rw [hTz]; exact hOK.T_pos
  obtain ⟨N0, hN0⟩ := first_weight_half_integral P z π hOK hk hz hT hty

  have hU : ∃ n : ℤ, ∑ i ∈ Finset.Icc 1 P.k, ((P.u i - P.u 1) + (P.u' i - P.u 1)) = n := by
    apply sum_int
    intro i hi
    obtain ⟨a, ha⟩ := hOK.int_u i hi
    obtain ⟨b, hb⟩ := hOK.int_u' i hi
    exact ⟨a + b, by rw [ha, hb]; push_cast; ring⟩
  have hRh : ∃ n : ℤ, ∑ i ∈ Finset.Icc 1 (P.k - 1), (M.rho P ρ i - P.u 1 - 1 / 2) = n := by
    apply sum_int
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    unfold M.rho
    rw [dif_pos ⟨hi1, hi2⟩]
    unfold M.Par.lo
    obtain ⟨a, ha⟩ := hOK.int_u (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    obtain ⟨b, hb⟩ := hOK.int_u' (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    rcases max_choice (P.u (i + 1)) (P.u' (i + 1)) with h | h
    · exact ⟨a + ((ρ ⟨i - 1, by omega⟩ : Fin _) : ℕ), by rw [h]; push_cast; linarith⟩
    · exact ⟨b + ((ρ ⟨i - 1, by omega⟩ : Fin _) : ℕ), by rw [h]; push_cast; linarith⟩
  obtain ⟨nU, hnU⟩ := hU
  obtain ⟨nR, hnR⟩ := hRh
  have hcU : ∑ i ∈ Finset.Icc 1 P.k, ((P.u i - P.u 1) + (P.u' i - P.u 1)) = uSum P - 2 * P.k * P.u 1 := by
    unfold uSum
    rw [Finset.sum_congr rfl (fun i _ => show (P.u i - P.u 1) + (P.u' i - P.u 1) = (P.u i + P.u' i) - 2 * P.u 1 by ring),
      Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [show P.k + 1 - 1 = P.k by omega]
    ring
  have hcR : ∑ i ∈ Finset.Icc 1 (P.k - 1), (M.rho P ρ i - P.u 1 - 1 / 2) =
      rhoSum P ρ - ((P.k : ℝ) - 1) * (P.u 1 + 1 / 2) := by
    unfold rhoSum
    rw [Finset.sum_congr rfl (fun i _ => show M.rho P ρ i - P.u 1 - 1 / 2 = M.rho P ρ i - (P.u 1 + 1 / 2) by ring),
      Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [show P.k - 1 + 1 - 1 = P.k - 1 by omega, Nat.cast_sub (by omega)]
    push_cast
    ring

  obtain ⟨t, ht⟩ : ∃ t : ℕ, (P.k : ℝ) * ((P.k : ℝ) - 1) = 2 * t := by
    obtain ⟨t, ht⟩ := Nat.even_mul_pred_self P.k
    refine ⟨t, ?_⟩
    have : ((P.k * (P.k - 1) : ℕ) : ℝ) = ((t + t : ℕ) : ℝ) := by rw [ht]
    push_cast [Nat.cast_sub (show 1 ≤ P.k by omega)] at this
    linarith
  refine ⟨nU - nR + (P.k + 1) * N0 + t, ?_⟩
  have e1 : uSum P = nU + 2 * P.k * P.u 1 := by linarith
  have e2 : rhoSum P ρ = nR + ((P.k : ℝ) - 1) * (P.u 1 + 1 / 2) := by linarith
  rw [e1, e2, hN0]
  push_cast
  linear_combination ht / 2
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
