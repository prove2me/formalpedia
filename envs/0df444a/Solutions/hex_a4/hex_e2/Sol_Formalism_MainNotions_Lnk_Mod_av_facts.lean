-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.av_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:58:52.777223+00:00
-- url     : https://prove2.me/submissions/8512b3f5-0fca-41e0-a27e-dfd5b6cf20b8

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_d2.hex_c5.Thm_Formalism_MainNotions_Lnk_Mod_s_sc
import Theorems.hex_b7.hex_9d.Thm_Formalism_MainNotions_Lnk_Mod_s_x
import Theorems.hex_4d.hex_32.Thm_Formalism_MainNotions_Lnk_Mod_top_of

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
variable (M : Mod Fm x) (hx : Fm.x1 < x)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
include hx
namespace Formalism.MainNotions.Lnk.Mod
theorem _root_.solution {eK c6 : ℝ} (hW : Win_at (Fm.L x (M.pt 0)) eK c6) {n : ℕ} (hn : n ∈ Fm.TTn x) :
    (Fm.L x M.i0).sc.a ≤ (M.av n : ℝ) ∧ (M.av n : ℝ) ≤ 2 * (Fm.L x M.i0).sc.a ∧
      |(M.av n : ℝ) / (Fm.L x M.i0).sc.b - x| ≤ 1 := by
  obtain ⟨t, ht⟩ := M.top_of 0 hn
  obtain ⟨-, -, -, -, -, -, -, -, h9, -, -, -, -, -, -, h16, -⟩ := hW
  have h1 := ((Fm.L x (M.pt 0)).aT_win t).1
  have h2 := h9 t
  have h3 := h16 t
  rw [(M.pt_w 0 t).1, ht, M.s_sc hx 0] at h1 h2 h3
  rw [M.s_x hx] at h3
  exact ⟨h1, h2, h3⟩
end Formalism.MainNotions.Lnk.Mod
