-- Prove2me | solution 1 for GlobalTheory.ExpDef.exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:06:44.056897+00:00
-- url     : https://prove2.me/submissions/b02df422-3fd0-4e18-b6ed-5237a4274b62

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
import Theorems.hex_a5.hex_ee.Thm_GlobalTheory_RingBasics_norm_p_lt
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_34.hex_b5.Thm_NormPrimeLtOne_Bridge_RingBasics_norm_p_lt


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
namespace GlobalTheory.ExpDef
theorem _root_.solution (K : FinExt l) (s : ℕ) {f : GQ l → PadicComplex l} (hf : ContinuousOn f (Gj K s)) :
    ∃ m : ℕ, ∀ g ∈ Gj K s, ‖(l : PadicComplex l) ^ m * f g‖ ≤ 1 := by
  have hc : IsCompact (Gj K s : Set (GQ l)) := (InfiniteGalois.fixingSubgroup_isClosed _).isCompact
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (GlobalTheory.RingBasics.norm_p_lt (p := l))).mul_const C
  rw [zero_mul] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨m, fun g hg => ?_⟩
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (hC g hg) (by positivity)).trans hm.le
end GlobalTheory.ExpDef
