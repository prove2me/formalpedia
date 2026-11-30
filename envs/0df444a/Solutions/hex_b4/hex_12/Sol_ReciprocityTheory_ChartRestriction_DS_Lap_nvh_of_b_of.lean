-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.nvh_of_b_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:55:43.082576+00:00
-- url     : https://prove2.me/submissions/75f3e24b-da7c-479f-8543-badd5c83e80e

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_81.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousLmulM
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
import Definitions.hex_36.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_MeasurableIndicatorNormSq
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_a7.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SIntShiftEqSmul
import Theorems.hex_ff.hex_e9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_sInt_shift_eq_smul
import Theorems.hex_f8.hex_91.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_repro_of_int
import Theorems.hex_01.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Fwd_nonzero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (hE : SigZeroStatement) (hS : BesselIntegralSquareIntegrable) (hπ : HCTypeWURepStatement)
    (hO : HaarOpenPosStatement) (hIG : S0.IntGStatement) (hIS : S0.IntSStatement)
    (hHWN : HaarWNStatement) : NVHOfBStatement := by
  intro hB k r z c u v b h hset
  obtain ⟨H, i1, i2, i3, σ₀, hDS, hU, hw⟩ := hE k r z c u v b h hset
  refine ⟨H, i1, i2, i3, σ₀, hDS, ?_⟩
  intro w₀ hw₀ Vp _ _ _ π hπW μG μS ν hG hSm hQ
  have : CompleteSpace Vp := FiniteDimensional.complete ℂ Vp
  obtain ⟨hF, ⟨a, C, ha, hdec⟩, T, μ, P, v₁, c₁, hv₁, hc₁, hμ, hP, hcoef⟩ := hw w₀ hw₀
  obtain ⟨d, hd⟩ := hF μG hG
  have hz := hset.2.2.1
  have hT := hset.2.2.2.1
  have hc := hset.2.2.2.2.1
  obtain ⟨⟨μW, hμW⟩, ⟨μN, hμN⟩⟩ := hHWN k r z hz hT
  have hπU := hπ k r z u Vp π hz hT hπW
  have hBD : IsBData z c u π μW μN := ⟨hz, hT, hc, hπW, hμW, hμN⟩
  obtain ⟨ξ, x₀, x, hx₀, hx, hne⟩ := hB k r z c u v b h hset T μ P z c Vp π μW μN hμ hP hBD v₁ hv₁
  have hw1 : ‖w₀‖ = 1 := by
    obtain ⟨P', _, hl⟩ := hw₀
    exact hl.1
  obtain ⟨hcont, hequiv, hmG, hmν, hL2⟩ :=
    hS k r H σ₀ w₀ a C Vp π z c u μG μS ν μW μN hU hdec ha hBD hG hSm hQ x₀ hx₀ ξ
  refine ⟨_, hmG, hmν, hequiv, hL2, ?_, ?_⟩
  · refine S0.Fwd.nonzero k r z c Vp π μG μS ν _ (fun h' hh' v' => hπU.2.1 h' hh' v') hG hSm hQ
      (hO k r μG hG) hcont hequiv ⟨x, hx, ?_⟩
    rw [sInt_shift_eq_smul z μW μN hμW hμN _ π (fun y => ⟪w₀, σ₀ y w₀⟫_ℂ) (psiCoef T μ P v₁ v₁) c₁ hcoef ξ
      x₀ x hx₀ hx]
    exact smul_ne_zero hc₁ hne
  · intro y hy
    exact S0.Dec.repro_of_int hIG hIS k r H σ₀ w₀ d a C Vp π z c μG μW μN hU hw1 hd hdec ha hz hT hπU hG
      hμW hμN x₀ hx₀ ξ y hy
end ReciprocityTheory.ChartRestriction.DS.Lap
