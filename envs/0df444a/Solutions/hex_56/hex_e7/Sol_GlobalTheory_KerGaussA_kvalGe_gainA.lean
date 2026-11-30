-- Prove2me | solution 1 for GlobalTheory.KerGaussA.kvalGe_gainA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:01:27.49901+00:00
-- url     : https://prove2.me/submissions/809e750d-22a6-4eb2-b30b-54a06d042efe

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_2e.hex_59.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_TransportFirstLevel
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_c7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeriesStatement
import Definitions.hex_3d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeOrbitGainWithoutOperator
import Theorems.hex_4b.hex_eb.Thm_GlobalTheory_KerGaussA_card_height_one
import Theorems.hex_0a.hex_62.Thm_GlobalTheory_KerGaussA_mem_dSet
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_KerGaussA_tsum_odd
import Theorems.hex_9a.hex_42.Thm_GlobalTheory_KerGaussA_kernel_bound
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_2d.hex_9b.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_yd_colLen_le
import Theorems.hex_40.hex_62.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_yd_one_le_colLen
import Theorems.hex_8e.hex_43.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_yd_size
import Theorems.hex_b0.hex_b1.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_young_second_row_length_count
import Theorems.hex_2b.hex_93.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_tieFrame
import Theorems.hex_98.hex_65.Thm_GlobalTheory_T_exists_integral_orbit_series


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob alG capG lsG deLoss dSet lgN DivAB)
open Formalism.GrowthSums (excessGain)
open Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights (young_second_row_length_count yd_size yd_one_le_colLen yd_colLen_le)
open Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel (tieFrame)
open GlobalTheory GlobalTheory.KerGaussA
namespace GlobalTheory.KerGaussA
theorem _root_.solution : ∀ (Lc : product_zeroth_first_parts.Loc) (ep : ℂ_[Lc.l]) (be : MvPowerSeries (ZMod Lc.d) ℂ_[Lc.l]), ‖ep‖ = 1 → BeStd Lc.l Lc.d be → OrbitPlaces.OrbitThetaExpansion Lc ep (-1) be → product_zeroth_first_parts.KvalGe Lc.N0 Lc.N1 Lc.l Lc.nu Lc.Th (gainA Lc) := by
  rintro Lc ep be hep ⟨σ, F, be0, om, oms, ζ, hD, rfl⟩ hB
  obtain ⟨U0, hU, hTh⟩ := GlobalTheory.T.exists_integral_orbit_series Lc ep σ F be0 om oms ζ hD hB
  have hp : ∀ s (c : Fin ((Lc.nu s).rowLen 0)), (Lc.nu s).colLen c ≤ Lc.N0 :=
    fun s c => (yd_colLen_le _ _).trans (Lc.nu_rows s)
  refine tieFrame Lc.l Lc.d Lc.N0 Lc.N1 Lc.nu hp Lc.Th ep _ hep ?_
  intro I n
  rw [hTh]
  clear hTh hB
  obtain ⟨hσ, hF, h1, h2, hO, hT, -⟩ := hD
  obtain ⟨J, rank_lt_alt, nu, hnu, TT⟩ := Lc
  obtain @⟨l, hl, h5, d, hd, hev, h2d, N0, N1, Th⟩ := J
  obtain ⟨ν, hν⟩ : ∃ ν, d = 2 * ν := by
    obtain ⟨k, hk⟩ := hev
    exact ⟨k, by omega⟩
  subst hν
  have : NeZero ν := ⟨by omega⟩
  refine (kernel_bound l ν (2 * ν / 2) N0 N1 (by omega) σ F be0 om oms hσ hF h1 h2 hO hT U0 hU TT
    (fun s => (nu s).rowLen 0) (fun s c => (nu s).colLen c) hp I n).trans (le_of_eq ?_)
  set Lc : product_zeroth_first_parts.Loc := ⟨⟨l, h5, 2 * ν, hev, h2d, N0, N1, Th⟩, rank_lt_alt, nu, hnu, TT⟩ with hLc
  have hal : alG TT (fun s => (nu s).rowLen 0) (fun s c => (nu s).colLen c) = alLoc Lc := by
    funext s
    unfold alG alLoc
    by_cases hs : s ∈ TT
    · rw [if_pos hs, if_pos (show s ∈ Lc.TT from hs)]
      exact card_height_one _
    · rw [if_neg hs, if_neg (show s ∉ Lc.TT from hs)]
  have hcap : capG TT (fun s => (nu s).rowLen 0) (fun s c => (nu s).colLen c) = Lc.cap := by
    funext s
    unfold capG
    rw [hal]
    unfold alLoc product_zeroth_first_parts.Loc.cap
    have hle : (nu s).rowLen 1 ≤ (nu s).rowLen 0 := (nu s).rowLen_anti 0 1 (Nat.zero_le _)
    by_cases hs : s ∈ Lc.TT
    · rw [if_pos hs, if_pos hs]
      show (nu s).rowLen 0 - ((nu s).rowLen 0 - (nu s).rowLen 1) = (nu s).rowLen 1
      omega
    · rw [if_neg hs, if_neg hs]
      rfl
  have hls : lsG TT (fun s => (nu s).rowLen 0) (fun s c => (nu s).colLen c) = fun s => Lc.size s - alLoc Lc s := by
    funext s
    unfold lsG
    rw [hal, ← yd_size]
    rfl
  rw [hcap, hls, hal]
  congr 2
  unfold excessGain gainA deLoss
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← tsum_odd _ (fun e he => if_neg (fun h => he h.1))]
  refine tsum_congr fun e => ?_
  have ho : Odd (2 * e + 1) := ⟨e, rfl⟩
  by_cases h : 2 * e + 1 ∈ dSet TT s
  · rw [if_pos h, if_neg (fun h' => h'.2 ((mem_dSet TT s e).1 h))]
  · rw [if_neg h, if_pos ⟨ho, fun h' => h ((mem_dSet TT s e).2 h')⟩]
end GlobalTheory.KerGaussA
