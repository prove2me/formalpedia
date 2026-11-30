-- Prove2me | solution 1 for GlobalTheory.TorsionFormCover.setIntegral_eq_smul_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:45:54.349425+00:00
-- url     : https://prove2.me/submissions/d78cf3d4-c9ee-4cc5-9bb2-716738ed41ea

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_e7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLeStatement
import Definitions.hex_ac.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralRatioStatement
import Definitions.hex_60.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralFinsetSumStatement
import Definitions.hex_b6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralZeroOfTwistedPeriodicStatement
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionTwistDecompositionStatement
import Definitions.hex_f3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinearStatement
import Definitions.hex_83.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtSuperconnFibreStatement
import Definitions.hex_09.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFinsetSumOfPeriodic
import Theorems.hex_e1.hex_ec.Thm_GlobalTheory_T_fundamental_domain_integral_ratio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionFormCover
namespace GlobalTheory.TorsionFormCover
theorem _root_.solution {g : ℕ} (M M' : Submodule ℤ (Fl g)) (hM : IsLat M) (hM' : IsLat M') (hle : M ≤ M')
    (D : Set (Fl g)) (hD : IsAddFundamentalDomain M D volume) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      (ψ : Fl g → V), Continuous ψ → (∀ l ∈ M', ∀ x, ψ (x + l) = ψ x) →
      ∀ D' : Set (Fl g), IsAddFundamentalDomain M' D' volume →
        ∫ x in D, ψ x = c • ∫ x in D', ψ x :=
  GlobalTheory.T.fundamental_domain_integral_ratio M M' hM hM' hle D hD
end GlobalTheory.TorsionFormCover
