-- Prove2me | solution 1 for CVQKD.Discrete.RadialExpansion.integral
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:33.101317+00:00
-- url     : https://prove2.me/submissions/5fe9b480-0624-4251-a6cf-9436b8183e8d

import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_c6.hex_ce.Def_CVQKD_Discrete_Synthesis_Contraction
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_35.hex_6d.Thm_CVQKD_Discrete_integrable_expansion
import Theorems.hex_ca.hex_ec.Thm_CVQKD_Discrete_pairShift_isometry
import Theorems.hex_9d.hex_fb.Thm_CVQKD_Discrete_radialContraction_spec
import Theorems.hex_b2.hex_db.Thm_CVQKD_Operator_measurableSet_truncatedDomain
import Theorems.hex_b0.hex_12.Thm_CVQKD_Operator_truncatedDomain_subset_matrixBall

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}

private theorem radialOperator_pointwise (hn : 0 < n) (g : ArrayCoeff K q) (Λ : ParameterMatrix)
    (x : Joint n (CanonicalCopy n)) :
    radialAmplitude g Λ • fiberMap _ (radialOperator n g Λ) x =
      ∑ i, g i Λ • copyUnit n i.1 i.2 x := by
  apply lp.ext
  funext d
  simp only [lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sum,Finset.sum_apply,copyUnit,fiberMap_apply]
  have he := (radialContraction_spec _ (pairShift_isometry hn) (fun i => g i Λ)).2
  have hh := DFunLike.congr_fun he (x d)
  simp only [smul_apply,radialMatrix,sum_apply] at hh
  exact hh

private theorem RadialExpansion.vectors (h : RadialExpansion n η g ψ) (hn : 0 < n) (h1 : η < 1)
    (i : Fin (K+1) × Fin q) :
    Integrable (fun Λ => g i Λ • normalizedCoherent n Λ) (truncatedMeasure n η) :=
  integrable_expansion hn ((ae_restrict_mem (measurableSet_truncatedDomain η)).mono
    (fun _ hx => truncatedDomain_subset_matrixBall h1 hx)) (h.first i)
end CVQKD.Discrete
end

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
variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}
open CVQKD.Discrete.RadialExpansion

theorem solution (h : RadialExpansion n η g ψ) (hn : 0 < n) (h1 : η < 1)
    (S : Set ParameterMatrix) :
    Integrable (fun Λ => radialAmplitude g Λ • radialVector n g Λ) (truncatedMeasure n η) ∧
    (∫ Λ in S, radialAmplitude g Λ • radialVector n g Λ ∂truncatedMeasure n η) =
      copyPiece n η g S := by
  let B (i : Fin (K+1) × Fin q) :=
    (copyUnit n i.1 i.2).comp (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap
  have hc := fun i => (B i).integrable_comp (h.vectors hn h1 i)
  have he (Λ : ParameterMatrix) : radialAmplitude g Λ • radialVector n g Λ =
      ∑ i, B i (g i Λ • normalizedCoherent n Λ) := by
    rw [radialVector,radialOperator_pointwise hn]
    simp only [map_smul]
    rfl
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hc i),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hc i).integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  exact (B i).integral_comp_comm (h.vectors hn h1 i).integrableOn
