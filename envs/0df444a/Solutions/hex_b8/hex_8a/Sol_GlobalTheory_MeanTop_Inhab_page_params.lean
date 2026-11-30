-- Prove2me | solution 1 for GlobalTheory.MeanTop.Inhab.page_params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:59:46.701163+00:00
-- url     : https://prove2.me/submissions/0db4d3f1-fa36-4c3f-a06f-3a43f89a459e

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLimDeg
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Theorems.hex_12.hex_d8.Thm_GlobalTheory_MeanTop_Inhab_chi_facts
import Theorems.hex_6c.hex_5b.Thm_GlobalTheory_MeanTop_Inhab_f_pos
import Theorems.hex_fe.hex_e2.Thm_GlobalTheory_MeanTop_Inhab_page_L
import Theorems.hex_f5.hex_95.Thm_GlobalTheory_MeanTop_Inhab_page_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField
noncomputable section
open GlobalTheory GlobalTheory.MeanTop GlobalTheory.MeanTop.Inhab
open Filter Topology
namespace GlobalTheory.MeanTop.Inhab
theorem _root_.solution (D : D7) (N kc : ℕ) (x S η : ℝ) (hrd : 4 ≤ D.host.rdE) (hx : 2187 ≤ x) (h1 : Real.log D.host.rdE ≤ x)
    (h2 : |dlogL D 1| ≤ x) (hk : kc < N) (hS0 : 0 ≤ S) (hS : ((kc : ℝ) + 1) * S ≤ Real.exp x)
    (hη : ((kc : ℝ) + 1) * η ≤ Real.exp x) : PageParams (page D N kc x S η) := by
  obtain ⟨c1, c2, c3⟩ := chi_facts D
  have hb : 0 < (page D N kc x S η).b := Real.exp_pos _
  have hL := page_L D N kc x S η
  refine ⟨c1, c2, c3, by show 1 ≤ x; linarith, by show (0 : ℝ) < 1; norm_num, hrd, by show 2 * (_ / 2) = D.host.rdE; ring,
    by show 0 < D.host.rdE / 2; linarith, by rw [hL]; exact h1, by rw [hL]; exact h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [page_b]; exact hS, by rw [page_b]; exact hη, hS0, le_rfl, ?_, ?_, ?_, ?_⟩
  · rw [hL]; show Real.log x ≤ x; linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]
  · show 1 ≤ Real.log (Real.log x)
    have e := Real.exp_one_lt_d9
    have e3 : Real.exp 3 ≤ x := by
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := by gcongr; linarith
      linarith
    have : 3 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr e3
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  · show 3 ≤ x ^ ((1 : ℝ) / 7)
    have : (3 : ℝ) = ((3 : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num; exact hx) (by norm_num)
  · show ((Fintype.card D.what₂.Tau : ℕ) : ℝ) ≤ D.R.f
    rw [D.what₂.card_Tau]
  · show (1 : ℝ) ≤ (N : ℝ) - kc
    have : (kc : ℝ) + 1 ≤ N := by exact_mod_cast hk
    linarith
  · show (1 : ℝ) ≤ D.R.f
    exact_mod_cast f_pos D
  · show (1 : ℝ) ≤ (kc : ℝ) + 1
    linarith [Nat.cast_nonneg (α := ℝ) kc]
  · show ((kc : ℝ) + 1) * 0 ≤ _; linarith
  · rw [hL]; exact le_rfl
  · show (0 : ℝ) ≤ _; linarith
  · show (0 : ℝ) + 2 * 0 * 0 ≤ _; linarith
end GlobalTheory.MeanTop.Inhab
