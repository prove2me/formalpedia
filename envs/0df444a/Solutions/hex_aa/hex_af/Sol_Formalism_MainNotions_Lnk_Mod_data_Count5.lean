-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.data_Count5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:26:32.570989+00:00
-- url     : https://prove2.me/submissions/856811f9-4eb8-4f64-bdd0-ecd46b819e83

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_4f.hex_45.Thm_Formalism_MainNotions_Lnk_sum_lifts
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6b.hex_c8.Thm_Formalism_MainNotions_Lnk_Mod_sum_places
import Theorems.hex_d2.hex_c5.Thm_Formalism_MainNotions_Lnk_Mod_s_sc
import Theorems.hex_48.hex_71.Thm_Formalism_MainNotions_Lnk_Mod_s_m
import Theorems.hex_87.hex_6b.Thm_Formalism_MainNotions_Lnk_Mod_s_f
import Theorems.hex_80.hex_23.Thm_Formalism_MainNotions_Lnk_Mod_s_k
import Theorems.hex_af.hex_85.Thm_Formalism_MainNotions_Lnk_Mod_s_La
import Theorems.hex_62.hex_0a.Thm_Formalism_MainNotions_Lnk_Mod_s_v
import Theorems.hex_a2.hex_41.Thm_Formalism_MainNotions_Lnk_Mod_s_lg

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
theorem _root_.solution (C : Consts) (h : ∀ u0 : M.e.A, Count_at (Fm.L x (M.pt u0)) C.cCount) :
    Count5 (M.data N CH etaB eB ηv ev) C := by
  intro u0 u
  obtain ⟨h1, h2, h3⟩ := h u0 u
  have hs : (∑ j ∈ SizeData₂.lifts (Fm.D x (M.pt u0)), (1 / ((Fm.D x (M.pt u0)).R.f : ℝ)) *
      ∑ τ : (Fm.D x (M.pt u0)).what₂.Tau,
        Real.log (wj (Fm.D x (M.pt u0)) j τ * (Fm.D x (M.pt u0)).host.v / Real.pi)) =
      ∑ j : Fin M.m, (1 / (M.f : ℝ)) * ∑ ρ : Fin M.f,
        Real.log ((M.data N CH etaB eB ηv ev).w u0 j ρ * (M.data N CH etaB eB ηv ev).v / Real.pi) := by
    rw [sum_lifts (Fm.D x (M.pt u0)) M.m (M.hm u0), M.s_f u0, M.s_v u0]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact (M.sum_places u0 j (fun y => Real.log (y * (Fm.D x M.i0).host.v / Real.pi))).symm
  rw [hs, M.s_m u0, M.s_lg u0, M.s_La hx u0, M.s_k u0] at h1
  rw [M.s_m u0, M.s_sc hx u0] at h2
  refine ⟨h1, h2, fun u' => ?_⟩
  have h4 := h3 u'
  rw [M.s_k u0] at h4
  exact h4
end Formalism.MainNotions.Lnk.Mod
