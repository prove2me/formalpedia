-- Prove2me | solution 1 for GlobalTheory.MeanTop.Inhab.exists_wts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:59:41.513708+00:00
-- url     : https://prove2.me/submissions/7668d520-ee1f-421f-9476-eb386bb8922a

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLimDeg
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Theorems.hex_de.hex_b2.Thm_GlobalTheory_MeanTop_Inhab_wts_isDiv
import Theorems.hex_51.hex_e8.Thm_GlobalTheory_MeanTop_Inhab_wts_hyp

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
theorem _root_.solution (ι : Type) (N kc p T Dd c0 Hb : ℕ) (h1 : 1 ≤ kc) (h2 : kc < p) (h3 : p < N) (h4 : N - p < p)
    (hT : 4 * Dd + 4 ≤ T) : ∃ b0 : ℝ, ∀ b, b0 ≤ b → ∃ W : Wts ι N, W.Hyp ∧ W.IsDiv ∧ W.kc = kc ∧ W.p = p ∧ W.T = T ∧
      W.Dd = Dd ∧ W.c0 = c0 ∧ W.b = b ∧ (Hb : ℤ) ≤ W.h0 ∧ 0 ≤ W.S ∧ ((kc : ℝ) + 1) * W.S ≤ b ∧
      ((kc : ℝ) + 1) * W.eta ≤ b := by
  obtain ⟨G, hG⟩ : ∃ G, G = 4 * (c0 + 2 * N + T + Dd + 1) + 1 + (24 * N * T + 1) + (T + Dd + 2) * (T + Dd + 2 + 2 * N) + Hb :=
    ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 4 * ((2 * N + c0 + (T + Dd + 1) * G * N + N) + (T + Dd + 1) * G * N + c0 + 2 * N) + 20 * N * T :=
    ⟨_, rfl⟩
  have p1 : (0 : ℝ) ≤ (((T + Dd + 1) * G * N + (T + Dd + 1) * V + 6 * N + 2 * c0 : ℕ) : ℝ) := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ ((kc : ℝ) + 1) * (((T : ℝ) + Dd + 1) * G * N) := by positivity
  have p3 : (0 : ℝ) ≤ ((kc : ℝ) + 1) * (2 * (N : ℝ) + c0) := by positivity
  refine ⟨(((T + Dd + 1) * G * N + (T + Dd + 1) * V + 6 * N + 2 * c0 : ℕ) : ℝ) / 2 +
      ((kc : ℝ) + 1) * (((T : ℝ) + Dd + 1) * G * N) + ((kc : ℝ) + 1) * (2 * (N : ℝ) + c0), fun b hb =>
    ⟨wts ι N kc p T Dd c0 G V b, wts_hyp ι N kc p T Dd c0 G V b h1 h2 h3 h4 hT (by omega) (by omega) (by omega) hV.ge
      (by linarith), wts_isDiv ι N kc p T Dd c0 G V b (by omega), rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
  · show (Hb : ℤ) ≤ ((T : ℤ) + Dd + 1) * G - 1
    have : (Hb : ℤ) + 1 ≤ G := by omega
    nlinarith [Int.natCast_nonneg T, Int.natCast_nonneg Dd, Int.natCast_nonneg Hb]
  · show (0 : ℝ) ≤ ((T : ℝ) + Dd + 1) * G * N
    positivity
  · show ((kc : ℝ) + 1) * (((T : ℝ) + Dd + 1) * G * N) ≤ b
    linarith
  · show ((kc : ℝ) + 1) * (2 * (N : ℝ) + ((c0 : ℤ) : ℝ)) ≤ b
    push_cast
    linarith
end GlobalTheory.MeanTop.Inhab
