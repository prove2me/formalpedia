-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.one_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:44.44608+00:00
-- url     : https://prove2.me/submissions/4cb9e818-7c5c-4e68-bf83-96321e76d361

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_10.hex_e7.Thm_GlobalTheory_Core_Rk_FamInh_recd_sameWord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh
namespace GlobalTheory.Core.RkOverModel
theorem _root_.solution (p p' : LvP) (ε : ℝ) :
    ¬ (fam p (fun _ => 0) 1).RKWeakOver (fun _ D => D = recd p' 0 0 0 1) ε := by
  rintro ⟨CT, x₀, h⟩
  have key : ∀ u₀ : ℕ, u₀ < Formalism.BasicNotions.Examples₂.R0.n → (0 : Formalism.BasicNotions.Examples₂.R0.A).val = u₀ := by
    intro u₀ hu
    obtain ⟨i, hi, -, u, D', u', rfl, h2, -⟩ := h x₀ le_rfl (0 : Formalism.BasicNotions.Examples₂.R0.A) u₀ hu
    have e : i = (0 : Formalism.BasicNotions.Examples₂.R0.A) := ((recd_sameWord p i 0 0 1 u p' 0 0 0 1 u').1 h2).1
    subst e
    exact hi
  exact zero_ne_one ((key 0 (by decide)).symm.trans (key 1 (by decide)))
end GlobalTheory.Core.RkOverModel
