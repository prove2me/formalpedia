-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.data_SlopeIneq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:32:50.670522+00:00
-- url     : https://prove2.me/submissions/ac7e1828-2792-4fd3-860f-0d98a0d01be7

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_31.hex_86.Thm_Formalism_MainNotions_Lnk_Mod_s_eq
import Theorems.hex_86.hex_a0.Thm_Formalism_MainNotions_Lnk_Mod_uF_eq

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
namespace Formalism.MainNotions.Lnk.Mod
theorem _root_.solution
    (h : ∀ u0 : M.e.A, ∀ HH : ℝ,
      sFrame (Fm.D x (M.pt u0)).div.Nu (Fm.D x (M.pt u0)).div.h - (Fm.D x (M.pt u0)).div.RR.muMinDual ≤ HH → 0 < HH →
      sFrame (Fm.D x (M.pt u0)).div.Nu (Fm.D x (M.pt u0)).div.h -
          Real.log (Fintype.card (Fm.D x (M.pt u0)).what₂.Word : ℝ) -
        (1 - (Fm.D x (M.pt u0)).what₂.delp)⁻¹ * (4 * uFrame (Fm.D x (M.pt u0)).div.Nu (Fm.D x (M.pt u0)).div.h *
            Real.log (1 + HH / uFrame (Fm.D x (M.pt u0)).div.Nu (Fm.D x (M.pt u0)).div.h) +
          (ηv u0 + 4 * Real.sqrt (ev u0)) * HH) ≤ (Fm.D x (M.pt u0)).div.RR.muDual) :
    (M.data N CH etaB eB ηv ev).SlopeIneq := by
  intro u0 _ _ _ _ _ h6 h7
  rw [M.s_eq u0 N CH etaB eB ηv ev] at h6 ⊢
  rw [M.uF_eq u0 N CH etaB eB ηv ev]
  exact h u0 _ h6 h7
end Formalism.MainNotions.Lnk.Mod
