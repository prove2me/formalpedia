-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.data_DIV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:34:10.922403+00:00
-- url     : https://prove2.me/submissions/86df982c-1149-4a9c-a11a-56a238b1dc44

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_d2.hex_c5.Thm_Formalism_MainNotions_Lnk_Mod_s_sc
import Theorems.hex_b7.hex_9d.Thm_Formalism_MainNotions_Lnk_Mod_s_x
import Theorems.hex_b9.hex_bc.Thm_Formalism_MainNotions_Lnk_Mod_s_eps
import Theorems.hex_48.hex_71.Thm_Formalism_MainNotions_Lnk_Mod_s_m
import Theorems.hex_af.hex_85.Thm_Formalism_MainNotions_Lnk_Mod_s_La
import Theorems.hex_3d.hex_78.Thm_Formalism_MainNotions_Lnk_Mod_point_base_constants_eq
import Theorems.hex_ba.hex_2a.Thm_Formalism_MainNotions_Lnk_Mod_s_Nc
import Theorems.hex_f6.hex_f6.Thm_Formalism_MainNotions_Lnk_Mod_s_card
import Theorems.hex_35.hex_e8.Thm_Formalism_MainNotions_Lnk_Mod_main_eq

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
theorem _root_.solution (C : Consts)
    (h : ∀ u0 : M.e.A, ∀ u, (Fm.D x (M.pt u0)).div.RR.muDual + (Fm.D x (M.pt u0)).div.h u - (Fm.L x (M.pt u0)).Fo ≤
      (Fm.L x (M.pt u0)).MAIN u +
      C.cDiv * ((Fm.D x (M.pt u0)).host.TT.card : ℝ) * (Fm.L x (M.pt u0)).sc.a * (Fm.L x (M.pt u0)).La +
      C.cDiv * ((Fm.D x (M.pt u0)).R.m : ℝ) * ((Fm.L x (M.pt u0)).B0 + (Fm.L x (M.pt u0)).Nc) *
        (Fm.L x (M.pt u0)).sc.x ^ (C.eDiv * (Fm.L x (M.pt u0)).sc.eps)) :
    (M.data N CH etaB eB ηv ev).DIV C := by
  intro u0 u
  have h1 := h u0 u
  rw [M.main_eq u0 N CH etaB eB ηv ev u, M.s_card u0, M.s_sc hx u0, M.s_La hx u0, M.s_m u0, M.point_base_constants_eq hx u0,
    M.s_Nc hx u0, M.s_x hx, M.s_eps] at h1
  exact h1
end Formalism.MainNotions.Lnk.Mod
