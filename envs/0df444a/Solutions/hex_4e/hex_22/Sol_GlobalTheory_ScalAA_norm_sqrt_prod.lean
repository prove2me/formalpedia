-- Prove2me | solution 1 for GlobalTheory.ScalAA.norm_sqrt_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:21:40.904706+00:00
-- url     : https://prove2.me/submissions/d6509a25-3e5e-4bb8-8487-a1eeb1d4a20b

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_16.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfiniteScalarBounds
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_05.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_AR_sqrt_pos
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b1.hex_89.Thm_Formalism_L2_Th1_E_Tor_norm_natCast
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ScalAA
open IsDedekindDomain NumberField
open Formalism.DivisionValues (vw lw)
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.ScalAA
theorem _root_.solution {ι : Type} (P : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ P, q i ≠ 0) (s : ι → K)
    (hs : ∀ i ∈ P, s i ^ 2 = (q i : K)) (n : ι → ℤ) (σ : K →+* ℂ) :
    ‖σ (∏ i ∈ P, s i ^ n i)‖ ≤ Real.exp (∑ i ∈ P, |(n i : ℝ)| * (Real.log (q i) / 2)) := by
  have hn : ∀ i ∈ P, ‖σ (s i)‖ = Real.sqrt (q i) := fun i hi => by
    have h1 : ‖σ (s i)‖ ^ 2 = (q i : ℝ) := by
      rw [← norm_pow, ← map_pow, hs i hi, map_natCast, Complex.norm_natCast]
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  rw [map_prod, norm_prod, Real.exp_sum]
  refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i hi => ?_
  have hq1 : (1 : ℝ) ≤ q i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hq i hi)
  have hpos : 0 < Real.sqrt (q i) := Real.sqrt_pos.2 (by linarith)
  rw [map_zpow₀, norm_zpow, hn i hi]
  have e : Real.sqrt (q i) ^ n i = Real.exp ((n i : ℝ) * (Real.log (q i) / 2)) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hpos, Real.log_sqrt (by linarith)]
    ring_nf
  rw [e, Real.exp_le_exp]
  have hl : 0 ≤ Real.log (q i) / 2 := by have := Real.log_nonneg hq1; linarith
  exact mul_le_mul_of_nonneg_right (le_abs_self _) hl
end GlobalTheory.ScalAA
