-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.data_HHBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:55:17.500113+00:00
-- url     : https://prove2.me/submissions/f52db5bd-f64a-40b6-a192-a9a0d3f2d9d8

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_d2.hex_c5.Thm_Formalism_MainNotions_Lnk_Mod_s_sc
import Theorems.hex_b7.hex_9d.Thm_Formalism_MainNotions_Lnk_Mod_s_x
import Theorems.hex_31.hex_86.Thm_Formalism_MainNotions_Lnk_Mod_s_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
open Formalism.MainNotions.Lnk.Mod
variable (M : Mod Fm x) (hx : Fm.x1 < x) (u0 : M.e.A)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
include hx
namespace Formalism.MainNotions.Lnk.Mod
theorem _root_.solution (C : Consts) (hC : C.cHH = CH)
    (h : ∀ u0 : M.e.A, sFrame (Fm.D x (M.pt u0)).div.Nu (Fm.D x (M.pt u0)).div.h + (Fm.D x (M.pt u0)).div.RR.muMax ≤
      (Fm.L x (M.pt u0)).sc.x ^ CH * (Fm.L x (M.pt u0)).sc.b)
    (hd : ∀ u0 : M.e.A, (Fm.D x (M.pt u0)).div.RR.muMinDual = -(Fm.D x (M.pt u0)).div.RR.muMax) :
    (M.data N CH etaB eB ηv ev).HHBound C := by
  intro u0
  have h1 := h u0
  rw [M.s_sc hx u0, M.s_x hx] at h1
  have hx0 : 0 < x := lt_trans (lt_trans one_pos Fm.one_lt_family_threshold) hx
  have hb : 0 < (Fm.L x M.i0).sc.b := Real.exp_pos _
  refine ⟨?_, mul_pos (Real.rpow_pos_of_pos hx0 _) hb, ?_⟩
  · rw [M.s_eq u0 N CH etaB eB ηv ev]
    show _ - (Fm.D x (M.pt u0)).div.RR.muMinDual ≤ x ^ CH * (Fm.L x M.i0).sc.b
    rw [hd u0]; linarith
  · rw [hC]; exact le_refl _
end Formalism.MainNotions.Lnk.Mod
