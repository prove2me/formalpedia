-- Prove2me | solution 1 for GlobalTheory.SplitTorus.first_flag_space_one_dimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:24:05.091356+00:00
-- url     : https://prove2.me/submissions/bf3bbb43-3ba6-4bcc-b87a-cd877f03ea9e

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.SplitTorus
theorem _root_.solution {a : ℕ} {j : Fin a → ℕ} {W : Flag n a} (hW : IsIsoFlag ε j W) (h : 0 < a)
    (hj : j ⟨0, h⟩ = 1) {e : Fin n → ℂ} (he : e ∈ W ⟨1, Nat.succ_lt_succ h⟩) (he0 : e ≠ 0)
    {y : Fin n → ℂ} (hy : y ∈ W ⟨1, Nat.succ_lt_succ h⟩) : ∃ t : ℂ, y = t • e := by
  have hr : Module.finrank ℂ (W ⟨1, Nat.succ_lt_succ h⟩) = 1 := by
    have h1 := hW.2.2.1 ⟨0, h⟩
    rw [show (Fin.castSucc ⟨0, h⟩ : Fin (a + 1)) = 0 from Fin.ext rfl, hW.1, finrank_bot, hj] at h1
    exact h1
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e, he⟩ : W ⟨1, Nat.succ_lt_succ h⟩)
    (fun h0 => he0 (congrArg Subtype.val h0))).1 hr ⟨y, hy⟩
  exact ⟨t, (congrArg Subtype.val ht).symm⟩
end GlobalTheory.SplitTorus
