-- Prove2me | solution 1 for GlobalTheory.T.quantumMinor_eq_unit_smul_of_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:41.911647+00:00
-- url     : https://prove2.me/submissions/2ff74e59-baf3-4fd0-8a5f-7cbd7afcb904

import Mathlib
import Definitions.hex_ca.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorEqUnitSmulOfRangeEq
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_5e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorEqUnitSmulOfRangeEqStatement
import Theorems.hex_cc.hex_a5.Thm_GlobalTheory_qminor_eq_smul_of_range_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [Ring A] [Algebra ℂ A] (n t : ℕ) (E : Fin n → Fin n → A) (a a₂ b b₂ : Fin t → Fin n), Formalism.REAL.GlRel E → Function.Injective a → Function.Injective a₂ → Function.Injective b → Function.Injective b₂ → Set.range a = Set.range a₂ → Set.range b = Set.range b₂ → ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ u, Formalism.REAL.qminor E a b u = e • Formalism.REAL.qminor E a₂ b₂ u := by
  first | exact @GlobalTheory.qminor_eq_smul_of_range_eq | exact GlobalTheory.qminor_eq_smul_of_range_eq | (intros; apply GlobalTheory.qminor_eq_smul_of_range_eq <;> assumption)
end _root_.GlobalTheory.T
