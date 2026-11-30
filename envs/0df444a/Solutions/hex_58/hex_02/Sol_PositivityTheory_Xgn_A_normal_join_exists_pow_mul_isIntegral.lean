-- Prove2me | solution 1 for PositivityTheory.Xgn.A_normal_join.exists_pow_mul_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:30.075737+00:00
-- url     : https://prove2.me/submissions/116e4214-ec2d-47b7-9d5f-e52c729365d3

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_34.hex_01.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCoherentGens
import Definitions.hex_15.hex_43.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_join_model
import Definitions.hex_9d.hex_76.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_normal_join
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_c1.hex_e3.Thm_GroundTheory_Arith_Toric_IsRationalPolyhedral_sup
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_74.hex_55.Thm_PositivityTheory_Xgn_A_chart_noeth_frac_mseg_join
import Theorems.hex_4d.hex_37.Thm_PositivityTheory_Xgn_A_chart_noeth_frac_ratio_eq
import Theorems.hex_9a.hex_3b.Thm_PositivityTheory_Xgn_A_coherent_gens_mem_spanOver
import Theorems.hex_b3.hex_9f.Thm_PositivityTheory_Xgn_A_coherent_gens_spanOver_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_normal_join
open PositivityTheory.Xgn.A_coherent_gens (mem_spanOver spanOver_le)
open PositivityTheory.Xgn.A_chart_noeth_frac (mseg_join ratio_eq)
open ReciprocityTheory.ChartRestriction.G.Geo (exists_pow_mul_mem_chartRing div_mem_chartRing)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
namespace PositivityTheory.Xgn.A_normal_join
theorem _root_.solution (R R' : Subalgebra O Ω) {r : Ω} (hr : IsIntegral R r)
    (h : ∀ a ∈ R', ∃ n : ℕ, IsIntegral R (r ^ n * a)) {v : Ω} (hv : IsIntegral R' v) :
    ∃ n : ℕ, IsIntegral R (r ^ n * v) := by
  obtain ⟨p, hp, hpv⟩ := hv
  choose m hm using fun i => h _ (p.coeff i).2
  let N := p.support.sup m
  let q : Polynomial Ω := Polynomial.C (r ^ N) * p.map (algebraMap R' Ω)
  have hq : q ∈ Polynomial.lifts (algebraMap (integralClosure R Ω) Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    refine ⟨⟨q.coeff i, ?_⟩, rfl⟩
    show IsIntegral R (q.coeff i)
    simp only [q, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hi : i ∈ p.support
    · have hle : m i ≤ N := Finset.le_sup hi
      have e : r ^ N * algebraMap R' Ω (p.coeff i) = r ^ (N - m i) * (r ^ m i * (p.coeff i : Ω)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]; rfl
      rw [e]
      exact (hr.pow _).mul (hm i)
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, mul_zero]
      exact isIntegral_zero
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts _).1 hq
  have h0 : Polynomial.aeval v Q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap Ω, hQ]
    simp only [q, map_mul, Polynomial.aeval_map_algebraMap]
    rw [Polynomial.aeval_def (R := R'), hpv, mul_zero]
  have h1 := isIntegral_leadingCoeff_smul Q v h0
  have h2 : algebraMap (integralClosure R Ω) Ω Q.leadingCoeff = r ^ N := by
    have hinj : Function.Injective (algebraMap (integralClosure R Ω) Ω) := Subtype.val_injective
    rw [← Polynomial.leadingCoeff_map_of_injective hinj, hQ]
    simp only [q]
    rw [(hp.map _).leadingCoeff_C_mul]
  rw [Algebra.smul_def, h2] at h1
  exact ⟨N, isIntegral_trans (A := integralClosure R Ω) _ h1⟩
end PositivityTheory.Xgn.A_normal_join
