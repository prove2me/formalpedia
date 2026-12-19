-- Prove2me | solution 1 for CVQKD.Discrete.duplicate_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:46:28.424535+00:00
-- url     : https://prove2.me/submissions/80f81122-3973-446f-9fce-654a9a19e7ed

import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_3f.hex_a1.Thm_CVQKD_Discrete_coeff_integrable
import Theorems.hex_69.hex_75.Thm_CVQKD_Discrete_scaled_coefficients
import Theorems.hex_55.hex_19.Thm_CVQKD_Discrete_solve_cutoff
import Theorems.hex_63.hex_67.Thm_CVQKD_Operator_finiteEnergyOperatorDomination
import Theorems.hex_f1.hex_00.Thm_CVQKD_Operator_integrable_coherentRankOne

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {K q : ℕ} {η : ℝ}

theorem solution (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) {ψ : PhysicalSpace n}
    (hψ : ψ ∈ pairCutoff n K) :
    ∃ b : ParameterMatrix → ℂ, Integrable b (truncatedMeasure n η) ∧
      Integrable (fun Λ => ‖b Λ‖^2) (truncatedMeasure n η) ∧
      (∫ Λ, ‖b Λ‖^2 ∂truncatedMeasure n η) ≤
        (q:ℝ)⁻¹^2 * (‖ψ‖^2 / (1 - errorBound n K η)) ∧
      piece n η b Set.univ = (q:ℂ)⁻¹ • ψ := by
  obtain ⟨v,hv,he⟩ := solve_cutoff hn h0 h1 herr hψ
  let b := fun Λ => (q:ℂ)⁻¹ * expansionCoeff v Λ
  have hw (Λ : ParameterMatrix) : ‖b Λ‖^2 = (q:ℝ)⁻¹^2 * ‖expansionCoeff v Λ‖^2 := by
    simp [b,mul_pow]
  have hi : Integrable (fun Λ => ‖expansionCoeff v Λ‖^2) (truncatedMeasure n η) :=
    ((finiteEnergyOperatorDomination n hn K h0 h1).2 v).1
  refine ⟨b,(coeff_integrable hn h1 v).const_mul _,?_,?_,?_⟩
  · simp_rw [hw]
    exact hi.const_mul _
  · simp_rw [hw]
    rw [integral_const_mul,← he]
    exact mul_le_mul_of_nonneg_left (scaled_coefficients hn h0 h1 herr hv) (sq_nonneg _)
  · simp only [piece,setIntegral_univ,b,mul_smul,integral_smul]
    rw [← he,truncatedOperator,ContinuousLinearMap.integral_apply
      (integrable_coherentRankOne n (by omega) h1)]
    simp only [expansionCoeff,coherentRankOne,InnerProductSpace.rankOne_apply]
