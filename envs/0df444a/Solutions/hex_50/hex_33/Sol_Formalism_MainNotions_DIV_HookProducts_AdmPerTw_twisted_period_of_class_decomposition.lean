-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.AdmPerTw.twisted_period_of_class_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:54:06.562618+00:00
-- url     : https://prove2.me/submissions/fa6a5937-11a6-4135-8287-80c9052d9bf4

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
import Definitions.hex_92.hex_96.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPerTw
import Theorems.hex_90.hex_a8.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPerTw_vAdd_dvd_le
import Theorems.hex_1c.hex_f7.Thm_P2M_Formalism_MainNotions_DIV_HookProducts_AdmPerTw_card_stabilizer_dvd__d51db86537c5
import Theorems.hex_a0.hex_61.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_vAdd_inv
import Theorems.hex_5b.hex_89.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_vAdd_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_97.hex_9a.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_inv
import Theorems.hex_87.hex_0e.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_mul
import Theorems.hex_ce.hex_c7.Thm_Formalism_MainNotions_WeightDegreeSizes_pair_add_ge
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPerTw
variable {D : D7}
namespace Formalism.MainNotions.DIV.HookProducts.AdmPerTw
theorem _root_.solution {Dx : DivX D} {T : TwForms D}
    (h : ∀ u μ, μ ≠ D.what₂.mu0 → Formalism.MainNotions.RT.PeriodPointConditions.PerDecTw D Dx T u μ) : Formalism.MainNotions.WeightDegreeSizes.TwistedPeriodIntegral D Dx T := by
  intro hD u μ hμ x hx F hF _
  obtain ⟨pc, hs, hi⟩ := h u μ hμ
  choose y hy hv using hi x hx F hF
  refine ⟨∑ c, ((Nat.card ((T.fm u μ).stabilizer₂ c) : ℕ) : D.what₂.LL)⁻¹ * y c, ?_, fun w hw => ?_⟩
  · rw [hs, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_inv₀, map_natCast, hy c]
  · refine Finset.sum_induction _ (fun t => t = 0 ∨ -ur D w (Formalism.MainNotions.WeilJacquetShalikaLaw.vDG D u w) ≤ (vAdd (D.plEq w) t : ℝ))
      (fun a b ha hb => Formalism.MainNotions.WeightDegreeSizes.pair_add_ge D w ha hb) (Or.inl rfl) fun c _ => ?_
    rcases hv c w hw with h0 | h0
    · left; rw [h0, mul_zero]
    by_cases hy0 : y c = 0
    · left; rw [hy0, mul_zero]
    right
    have hn0 : ((Nat.card ((T.fm u μ).stabilizer₂ c) : ℕ) : D.what₂.LL) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [OrbitPlaces.vAdd_mul w (inv_ne_zero hn0) hy0, OrbitPlaces.vAdd_inv w hn0]
    have hb := vAdd_dvd_le (D := D) w (D.mem u).C.DGam_pos.ne' (card_stabilizer_dvd₂ hD T u μ c)
    have h0' : (0 : ℝ) ≤ (vAdd (D.plEq w) (y c) : ℝ) := by exact_mod_cast h0
    unfold Formalism.MainNotions.WeilJacquetShalikaLaw.vDG
    push_cast
    linarith
end Formalism.MainNotions.DIV.HookProducts.AdmPerTw
