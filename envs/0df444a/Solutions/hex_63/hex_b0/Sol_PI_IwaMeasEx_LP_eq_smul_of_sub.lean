-- Prove2me | solution 1 for PI.IwaMeasEx.LP.eq_smul_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:18:13.897248+00:00
-- url     : https://prove2.me/submissions/2c33daa1-e3ee-4884-b283-2979d972269d

import Definitions.hex_a9.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_TBlkEqTFMulProdTV
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
import Theorems.hex_00.hex_a3.Thm_PI_IwaMeasEx_LP_exists_coef
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.LP
open MeasureTheory MeasureTheory.Measure Topology Set NumberField
open scoped ENNReal NNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.L2.S.S7.WittLeviSubgroups PI.IwaMeasEx.AfT
variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
namespace PI.IwaMeasEx.LP
theorem _root_.solution (H : Subgroup G) (hc : IsClosed (H : Set G)) {μ1 μ2 : Measure G} (n1 : μ1 ≠ 0)
    (s1 : μ1 (H : Set G)ᶜ = 0) (c1 : ∀ s : Set G, IsCompact s → μ1 s ≠ ⊤) (i1 : ∀ h ∈ H, μ1.map (fun x => h * x) = μ1)
    (n2 : μ2 ≠ 0) (s2 : μ2 (H : Set G)ᶜ = 0) (c2 : ∀ s : Set G, IsCompact s → μ2 s ≠ ⊤)
    (i2 : ∀ h ∈ H, μ2.map (fun x => h * x) = μ2) : ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ μ2 = κ • μ1 := by
  obtain ⟨a1, h1⟩ := exists_coef H hc s1 c1 i1
  obtain ⟨a2, h2⟩ := exists_coef H hc s2 c2 i2
  have ha1 : (a1 : ℝ≥0∞) ≠ 0 := by
    intro h; apply n1; rw [h1, ENNReal.smul_def, h, zero_smul]
  have ha2 : (a2 : ℝ≥0∞) ≠ 0 := by
    intro h; apply n2; rw [h2, ENNReal.smul_def, h, zero_smul]
  refine ⟨(a2 : ℝ≥0∞) / a1, (ENNReal.div_pos ha2 ENNReal.coe_ne_top).ne', ENNReal.div_ne_top ENNReal.coe_ne_top ha1, ?_⟩
  rw [h1, h2, ENNReal.smul_def a1, ENNReal.smul_def a2, smul_smul, ENNReal.div_mul_cancel ha1 ENNReal.coe_ne_top]
end PI.IwaMeasEx.LP
