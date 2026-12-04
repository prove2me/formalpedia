-- Prove2me | solution 2 for PositivityTheory.ThKF0.Grow.htBd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:06:44.956271+00:00
-- url     : https://prove2.me/submissions/c330cc67-b177-47db-bb49-83a8f5c882c5

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Theorems.hex_d4.hex_b0.Thm_PositivityTheory_ThKF0_Grow_Ht_exists_entries
import Theorems.hex_de.hex_fe.Thm_PositivityTheory_ThKF0_Grow_Ht_bd_bilin
import Theorems.hex_2e.hex_0c.Thm_GlobalTheory_AdelicU_heightGL_inv
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Ht
namespace PositivityTheory.ThKF0.Grow
theorem _root_.solution : HtBd := by
  intro F E _ _ _ _ _ σ n d X W M
  obtain ⟨ι, _, β, C, hC, hβ⟩ := exists_entries F E
  obtain ⟨m₀, K, hm₀, hK, h₀⟩ := bd_bilin β M.co.e
  refine ⟨m₀ + K * C * C, by positivity, fun g h => ?_⟩
  obtain ⟨a, ha, ha', hA⟩ := hβ n (g⁻¹).1
  obtain ⟨b, hb, hb', hB⟩ := hβ d (h⁻¹).1
  have eg : heightGL F (g⁻¹).1 = ht g := heightGL_inv F g.1
  have eh : heightGL F (h⁻¹).1 = ht h := heightGL_inv F h.1
  rw [eg] at ha' hA
  rw [eh] at hb' hB
  have hbd := h₀ (mat g⁻¹) (mat h⁻¹) (sOf M g h) a b (C * ht g) (C * ht h) (mul_nonneg hC (ht g).2)
    (mul_nonneg hC (ht h).2) (fun _ => rfl) hA hB
  have hx : (0 : ℝ) ≤ ht g := (ht g).2
  have hy : (0 : ℝ) ≤ ht h := (ht h).2
  generalize (ht g : ℝ) = x at *
  generalize (ht h : ℝ) = y at *
  have h0 : 0 ≤ x * y := mul_nonneg hx hy
  have h1 : 0 ≤ K * C * C * (x * y) := by positivity
  refine ⟨a * b * m₀, Nat.mul_pos (Nat.mul_pos ha hb) hm₀, ?_, hbd.fin, fun w => ?_⟩
  · push_cast
    have : (a : ℝ) * b ≤ x * y := mul_le_mul ha' hb' (Nat.cast_nonneg _) hx
    nlinarith [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) m₀)]
  · obtain ⟨w', e, hw'⟩ := hbd.inf w
    refine ⟨w', e, hw'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have : (0 : ℝ) ≤ m₀ * (x * y) := by positivity
    nlinarith
end PositivityTheory.ThKF0.Grow
