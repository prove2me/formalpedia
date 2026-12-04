-- Prove2me | solution 1 for GlobalTheory.ExpDef.small_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:13:35.798978+00:00
-- url     : https://prove2.me/submissions/7492ed21-81b9-4133-a054-446ab3b4c032

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_2a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinfStatement
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundaryStatement
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1BallCocycleLogCyclotomicStatement
import Definitions.hex_fe.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodDataStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevel
import Theorems.hex_8c.hex_af.Thm_GlobalTheory_ExpDef_q_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpDef
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Filter Topology
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
variable (AI : LocAinf l P)
variable {AI}
variable (T : LocTied l P AI)
include T
namespace GlobalTheory.ExpDef
theorem _root_.solution (n k : ℕ) {c : ℚ_[l]} (hc : ‖c‖ ≤ ‖(l : ℚ_[l]) ^ k‖) : Small AI n k (qB P c) := by
  have hl : ((l : ℕ) : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have h : ‖c / (l : ℚ_[l]) ^ k‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ hc (norm_nonneg _)
  obtain ⟨a, ha⟩ := q_int T h
  refine ⟨a, ?_⟩
  rw [ha, ← map_natCast (qB P), ← map_pow, ← map_mul, mul_div_cancel₀ _ hl, sub_self]
  exact zero_mem _
end GlobalTheory.ExpDef
