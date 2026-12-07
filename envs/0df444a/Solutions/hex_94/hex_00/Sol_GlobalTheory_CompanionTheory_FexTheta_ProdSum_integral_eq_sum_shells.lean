-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.ProdSum.integral_eq_sum_shells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:19.788956+00:00
-- url     : https://prove2.me/submissions/b3a8cb26-53cd-4c75-ae5d-2d8e69fc42b2

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_1b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupport
import Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
import Theorems.hex_67.hex_93.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_unQ_eq_ordShell
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_26.hex_35.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_unique
import Theorems.hex_a9.hex_f0.Thm_GroundTheory_LocalField_hasSum_setIntegral_ordShell
import Theorems.hex_44.hex_82.Thm_GroundTheory_LocalField_measurableSet_ordShell
import Theorems.hex_79.hex_cc.Thm_GroundTheory_LocalField_setIntegral_ordShell_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.ProdSum
open GlobalTheory.CompanionTheory.ThetaUnits
namespace GlobalTheory.CompanionTheory.FexTheta.ProdSum
theorem _root_.solution {v : Pl} {F : (Qv v)ˣ → ℂ} (hm : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) (N : ℕ)
    (h0 : ∀ k : ℤ, (N : ℤ) < |k| → ∀ u ∈ unQ v, F (unifUnit (Qv v) ^ k * u) = 0) :
    ∫ x, F x ∂multHaar (Qv v) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ∫ u in unQ v, F (unifUnit (Qv v) ^ k * u) ∂multHaar (Qv v) := by
  have hshell : ∀ k : ℤ, ∫ u in ordShell (Qv v) k, F u ∂multHaar (Qv v) =
      ∫ u in unQ v, F (unifUnit (Qv v) ^ k * u) ∂multHaar (Qv v) := by
    intro k
    have := setIntegral_ordShell_mul F (unifUnit (Qv v) ^ k) 0
    rwa [ord_unifUnit_zpow, add_zero, ← unQ_eq_ordShell] at this
  have hzero : ∀ x : (Qv v)ˣ, (N : ℤ) < |ord (x : Qv v)| → F x = 0 := by
    intro x hx
    have hu : unifUnit (Qv v) ^ (-ord (x : Qv v)) * x ∈ unQ v := by
      rw [unQ_eq_ordShell, mem_ordShell, ord_units_mul, ord_unifUnit_zpow]
      omega
    have := h0 _ hx _ hu
    rwa [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul] at this
  set T : Set (Qv v)ˣ := ⋃ k ∈ Finset.Icc (-(N : ℤ)) N, ordShell (Qv v) k with hT
  have hTm : MeasurableSet T :=
    Finset.measurableSet_biUnion _ fun k _ => measurableSet_ordShell k
  have hTf : multHaar (Qv v) T ≠ ⊤ := by
    refine (measure_biUnion_lt_top (Finset.finite_toSet _) fun k _ => ?_).ne
    rw [multHaar_ordShell]
    exact ENNReal.one_lt_top
  have hind : T.indicator F = F := by
    funext x
    by_cases hx : x ∈ T
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      refine (hzero x ?_).symm
      by_contra hle
      refine hx (Set.mem_biUnion (x := ord (x : Qv v)) ?_ rfl)
      rw [Finset.coe_Icc, Set.mem_Icc]
      exact abs_le.mp (not_lt.mp hle)
  have hint : Integrable F (multHaar (Qv v)) := by
    rw [← hind, integrable_indicator_iff hTm]
    exact Measure.integrableOn_of_bounded hTf hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  have hs := hasSum_setIntegral_ordShell hint
  have hs2 : HasSum (fun k : ℤ => ∫ u in ordShell (Qv v) k, F u ∂multHaar (Qv v))
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N, ∫ u in ordShell (Qv v) k, F u ∂multHaar (Qv v)) :=
    hasSum_sum_of_ne_finset_zero (fun k hk => by
      rw [hshell]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => h0 k ?_ u hu
      by_contra hle
      exact hk (Finset.mem_Icc.mpr (abs_le.mp (not_lt.mp hle))))
  rw [hs.unique hs2]
  exact Finset.sum_congr rfl fun k _ => hshell k
end GlobalTheory.CompanionTheory.FexTheta.ProdSum
