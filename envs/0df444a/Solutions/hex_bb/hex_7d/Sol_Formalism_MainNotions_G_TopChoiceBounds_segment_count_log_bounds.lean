-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.segment_count_log_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:32:28.637139+00:00
-- url     : https://prove2.me/submissions/7b60660e-c48d-44a5-85b7-7b2397d670ea

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_ab.hex_12.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_sub
import Theorems.hex_30.hex_5a.Thm_Formalism_MainNotions_G_TopChoiceBounds_logBoundConstant_pos
import Theorems.hex_a5.hex_76.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_goodU_pos
import Theorems.hex_37.hex_a2.Thm_Formalism_MainNotions_G_TopChoiceBounds_one_le_log_of_three_le_bis
import Theorems.hex_07.hex_bb.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_size
import Theorems.hex_6b.hex_46.Thm_Formalism_GrowthSums_Top_topCount


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (r : ℕ) (h : ℝ) (hr : 1 ≤ r) (hh : 0 ≤ h) : ∃ Ce : ℝ, 0 < Ce ∧ ∀ de x : ℝ, 0 < de → de ≤ 1 → 3 ≤ x →
    (goodG' r de h x : ℝ) ≤ Ce * Real.log x / de ∧ (orbitWindowCount r de h x : ℝ) ≤ Ce * Real.log x ∧
    (orbitWindowCount r de h x : ℝ) ≤ 20 * (goodG' r de h x : ℝ) * de ∧
    ∀ (n' : ℕ) (TT : Finset (Fin n')) (L₂ K : ℕ), 3 * goodG' r de h x ≤ n' → IsGoodOrbit n' TT L₂ K r de h x →
      (n' : ℝ) * de / (Ce * Real.log x) ≤ TT.card ∧ (TT.card : ℝ) ≤ 40 * n' * de := by
  have hC := logBoundConstant_pos r h hh
  refine ⟨20 * logBoundConstant r h, by positivity, ?_⟩
  intro de x hde hde1 hx
  obtain ⟨a1, a2, a3⟩ := bc_size r de h x hh hde hde1 hx
  have hlx := one_le_log_of_three_le_bis hx
  have hCl : 0 < logBoundConstant r h * Real.log x := by positivity
  have hGd : 0 < (goodG' r de h x : ℝ) * de := by positivity
  refine ⟨?_, by nlinarith, by nlinarith, ?_⟩
  · rw [le_div_iff₀ hde]; nlinarith
  intro n' TT L₂ K h3 hg
  have c1 : (orbitSmallMultiplicity r h x + 1) * ((6 * r + 1) * goodU de) ≤ n' := by
    have : (orbitSmallMultiplicity r h x + 1) * ((6 * r + 1) * goodU de) ≤ goodG' r de h x := by
      unfold goodG' goodEll
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨t1, t2⟩ := Formalism.GrowthSums.Top.topCount n' (TT.map Fin.valEmbedding) L₂ K r (goodU de) (orbitSmallMultiplicity r h x)
    (goodG' r de h x) (orbitWindowCount r de h x) hr (bc_goodU_pos hde) c1 le_rfl (bc_sub TT) hg
  rw [Finset.card_map] at t1 t2
  have t1' : (n' : ℝ) ≤ (TT.card : ℝ) * (goodG' r de h x : ℝ) := by exact_mod_cast t1
  have t2' : (TT.card : ℝ) * (goodG' r de h x : ℝ) ≤ (orbitWindowCount r de h x : ℝ) * ((n' : ℝ) + (goodG' r de h x : ℝ)) := by
    exact_mod_cast t2
  have h3' : 3 * (goodG' r de h x : ℝ) ≤ (n' : ℝ) := by exact_mod_cast h3
  have hN0 : (0 : ℝ) ≤ TT.card := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
  constructor
  · rw [div_le_iff₀ (by positivity)]
    calc (n' : ℝ) * de ≤ (TT.card : ℝ) * (goodG' r de h x : ℝ) * de := by gcongr
      _ = (TT.card : ℝ) * ((goodG' r de h x : ℝ) * de) := by ring
      _ ≤ (TT.card : ℝ) * (20 * logBoundConstant r h * Real.log x) := by
        apply mul_le_mul_of_nonneg_left _ hN0
        nlinarith
  · have hnG : (n' : ℝ) + (goodG' r de h x : ℝ) ≤ 4 / 3 * n' := by linarith
    have hfin : (TT.card : ℝ) * (goodG' r de h x : ℝ) ≤ (22.4 * de * n') * (goodG' r de h x : ℝ) := by
      calc (TT.card : ℝ) * (goodG' r de h x : ℝ) ≤ (orbitWindowCount r de h x : ℝ) * ((n' : ℝ) + (goodG' r de h x : ℝ)) := t2'
        _ ≤ (16.8 * ((goodG' r de h x : ℝ) * de)) * ((n' : ℝ) + (goodG' r de h x : ℝ)) := by gcongr
        _ ≤ (16.8 * ((goodG' r de h x : ℝ) * de)) * (4 / 3 * n') := by gcongr
        _ = (22.4 * de * n') * (goodG' r de h x : ℝ) := by ring
    have := le_of_mul_le_mul_right hfin a3
    have hnd : 0 ≤ (n' : ℝ) * de := by positivity
    linarith
end Formalism.MainNotions.G.TopChoiceBounds
